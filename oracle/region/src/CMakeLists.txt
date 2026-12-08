# Copyright (c) 2026 Advanced Micro Devices, Inc.
# SPDX-License-Identifier: MIT

# rj_kernel_equiv core. The region executor runs a recorded instruction sequence on a
# standalone wave from a given machine state and captures the resulting state.
add_library(
    rj_kernel_equiv_core
    STATIC
    effects.cpp
    json.cpp
    location.cpp
    machine_state.cpp
    region_executor.cpp
    target.cpp
)
target_include_directories(
    rj_kernel_equiv_core
    PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}
)
# The execution-capable ISA registry (via RJ_TOOL_OBJECT_LIBS) is required: the
# model-only registry leaves Instruction::execute null.
target_link_libraries(
    rj_kernel_equiv_core
    PUBLIC ${RJ_TOOL_OBJECT_LIBS} util Threads::Threads
)
rj_configure_target(rj_kernel_equiv_core PRIVATE_INCLUDES WARNINGS)

# lean-rj-isa oracle O2 driver: run one region case (JSON in, outcome and MachineState JSON
# out).
add_executable(rj_region_run region_run.cpp)
target_link_libraries(rj_region_run PRIVATE rj_kernel_equiv_core)
rj_configure_target(rj_region_run PRIVATE_INCLUDES WARNINGS)

if(BUILD_TESTING)
    include(GoogleTest)
    add_executable(
        rj_kernel_equiv_tests
        ${PROJECT_SOURCE_DIR}/tests/kernel_equiv/region_executor_test.cpp
    )
    target_include_directories(
        rj_kernel_equiv_tests
        PRIVATE ${PROJECT_SOURCE_DIR}/tests/kernel_equiv
    )
    target_link_libraries(
        rj_kernel_equiv_tests
        PRIVATE rj_kernel_equiv_core GTest::gtest_main
    )
    rj_configure_target(rj_kernel_equiv_tests TEST)
    rj_add_gtest_tests(rj_kernel_equiv_tests TEST_PREFIX "kernel_equiv.")
endif()
