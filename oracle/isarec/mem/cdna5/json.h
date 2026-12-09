// SPDX-License-Identifier: MIT
/// @file json.h
/// @brief JSON text helpers of the memory recorder (hex numbers are `0x`-prefixed lower case;
/// byte strings and lane arrays are unprefixed lower-case hex, element 0 first, each element
/// big-endian digits).
#pragma once

#include <cstdint>
#include <cstdio>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace memrec {

inline std::string json_quote(const std::string &s) {
  std::string o = "\"";
  for (unsigned char ch : s) {
    if (ch == '"' || ch == '\\') {
      o += '\\';
      o += static_cast<char>(ch);
    } else if (ch < 0x20 || ch >= 0x7f) {
      char b[8];
      std::snprintf(b, sizeof b, "\\u%04x", ch);
      o += b;
    } else {
      o += static_cast<char>(ch);
    }
  }
  return o + "\"";
}

inline std::string hex32(uint32_t v) {
  char b[16];
  std::snprintf(b, sizeof b, "0x%08x", v);
  return b;
}
inline std::string hex64(uint64_t v) {
  char b[24];
  std::snprintf(b, sizeof b, "0x%016llx", static_cast<unsigned long long>(v));
  return b;
}
inline std::string qh32(uint32_t v) { return json_quote(hex32(v)); }
inline std::string qh64(uint64_t v) { return json_quote(hex64(v)); }
inline std::string jbool(bool b) { return b ? "true" : "false"; }
inline std::string jnum(uint64_t v) { return std::to_string(v); }
inline std::string jint(int64_t v) { return std::to_string(v); }

/// Unprefixed hex of a byte string (byte 0 first).
inline std::string hex_bytes(std::span<const uint8_t> b) {
  static const char *d = "0123456789abcdef";
  std::string o;
  o.reserve(b.size() * 2);
  for (uint8_t x : b) {
    o += d[x >> 4];
    o += d[x & 15];
  }
  return o;
}
inline std::string qbytes(std::span<const uint8_t> b) { return "\"" + hex_bytes(b) + "\""; }

/// Unprefixed hex of an array of @p digits-wide elements (element 0 first).
template <typename T> std::string hex_elems(std::span<const T> a, unsigned digits) {
  std::string o;
  o.reserve(a.size() * digits);
  char b[24];
  for (T v : a) {
    std::snprintf(b, sizeof b, "%0*llx", static_cast<int>(digits),
                  static_cast<unsigned long long>(v));
    o += b;
  }
  return o;
}
template <typename T> std::string qelems(std::span<const T> a, unsigned digits) {
  return "\"" + hex_elems(a, digits) + "\"";
}

using Fields = std::vector<std::pair<std::string, std::string>>;

inline std::string object(const Fields &kv) {
  std::string o = "{";
  bool first = true;
  for (const auto &[k, v] : kv) {
    o += (first ? "\"" : ",\"") + k + "\":" + v;
    first = false;
  }
  return o + "}";
}

} // namespace memrec
