/* lean_native_rt.c: Closed 1-to-1 C-ABI shim library for LeanNative (synced with RuntimeAbi.lean). */
#include <lean/lean.h>

#ifdef __cplusplus
extern "C" {
#endif

LEAN_EXPORT lean_obj_res lean_native_rt_box(size_t a0);
LEAN_EXPORT size_t lean_native_rt_unbox(b_lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_is_scalar(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint32(uint32_t a0);
LEAN_EXPORT unsigned lean_native_rt_unbox_uint32(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint64(uint64_t a0);
LEAN_EXPORT uint64_t lean_native_rt_unbox_uint64(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_box_usize(size_t a0);
LEAN_EXPORT size_t lean_native_rt_unbox_usize(b_lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_inc(b_lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_dec(lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_inc_ref(b_lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_dec_ref(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_is_exclusive_obj(b_lean_obj_arg a0);
LEAN_EXPORT unsigned lean_native_rt_obj_tag(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_ctor(unsigned a0, unsigned a1, unsigned a2);
LEAN_EXPORT lean_obj_res lean_native_rt_reuse_or_alloc_ctor(lean_obj_arg a0, unsigned a1, unsigned a2, unsigned a3);
LEAN_EXPORT unsigned lean_native_rt_ctor_num_objs(b_lean_obj_arg a0);
LEAN_EXPORT b_lean_obj_res lean_native_rt_ctor_get(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set(b_lean_obj_arg a0, unsigned a1, lean_obj_arg a2);
LEAN_EXPORT void lean_native_rt_ctor_set_tag(b_lean_obj_arg a0, uint8_t a1);
LEAN_EXPORT uint8_t lean_native_rt_ctor_get_uint8(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint8(b_lean_obj_arg a0, unsigned a1, uint8_t a2);
LEAN_EXPORT uint16_t lean_native_rt_ctor_get_uint16(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint16(b_lean_obj_arg a0, unsigned a1, uint16_t a2);
LEAN_EXPORT uint32_t lean_native_rt_ctor_get_uint32(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint32(b_lean_obj_arg a0, unsigned a1, uint32_t a2);
LEAN_EXPORT uint64_t lean_native_rt_ctor_get_uint64(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint64(b_lean_obj_arg a0, unsigned a1, uint64_t a2);
LEAN_EXPORT uint8_t lean_native_rt_ptr_eq(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_add(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_eq(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_le(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_get_size(b_lean_obj_arg a0);
LEAN_EXPORT size_t lean_native_rt_array_size(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_array_uget(b_lean_obj_arg a0, size_t a1);
LEAN_EXPORT b_lean_obj_res lean_native_rt_array_uget_borrowed(b_lean_obj_arg a0, size_t a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_to_list(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_array_with_capacity(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_byte_array(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_push(lean_obj_arg a0, uint8_t a1);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_size(lean_obj_arg a0);
LEAN_EXPORT size_t lean_native_rt_sarray_size(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_byte_array_uget(lean_obj_arg a0, size_t a1);
LEAN_EXPORT uint8_t lean_native_rt_byte_array_get(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_byte_array_fget(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_uset(lean_obj_arg a0, size_t a1, uint8_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_set(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_fset(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_push(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_fget(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_get(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_fset(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_set(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_uset(lean_obj_arg a0, size_t a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_pop(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_array_fswap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_swap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_mk_array(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_sub(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mul(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_div(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mod(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_lt(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_land(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lor(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lxor(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftl(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftr(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT size_t lean_native_rt_usize_of_nat(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_uint64_to_nat(uint64_t a0);
LEAN_EXPORT lean_obj_res lean_native_rt_uint32_to_nat(uint32_t a0);
LEAN_EXPORT lean_obj_res lean_native_rt_uint8_to_nat(uint8_t a0);
LEAN_EXPORT lean_obj_res lean_native_rt_usize_to_nat(size_t a0);
LEAN_EXPORT uint64_t lean_native_rt_uint64_of_nat(lean_obj_arg a0);
LEAN_EXPORT uint32_t lean_native_rt_uint32_of_nat(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_uint8_of_nat(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_st_mk_ref(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_get(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_swap(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_take(lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_ctor_set_usize(lean_obj_arg a0, unsigned a1, size_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_closure(void* a0, unsigned a1, unsigned a2);
LEAN_EXPORT void lean_native_rt_closure_set(lean_obj_arg a0, unsigned a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_1(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_2(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_3(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_4(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_5(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_6(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_7(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_8(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_9(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_10(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_11(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_12(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_13(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_14(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_15(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_16(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15, lean_obj_arg a16);

LEAN_EXPORT lean_obj_res lean_native_rt_box(size_t a0) { return lean_box(a0); }
LEAN_EXPORT size_t lean_native_rt_unbox(b_lean_obj_arg a0) { return lean_unbox(a0); }
LEAN_EXPORT uint8_t lean_native_rt_is_scalar(b_lean_obj_arg a0) { return lean_is_scalar(a0) ? 1 : 0; }
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint32(uint32_t a0) { return lean_box_uint32(a0); }
LEAN_EXPORT unsigned lean_native_rt_unbox_uint32(b_lean_obj_arg a0) { return lean_unbox_uint32(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint64(uint64_t a0) { return lean_box_uint64(a0); }
LEAN_EXPORT uint64_t lean_native_rt_unbox_uint64(b_lean_obj_arg a0) { return lean_unbox_uint64(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_box_usize(size_t a0) { return lean_box_usize(a0); }
LEAN_EXPORT size_t lean_native_rt_unbox_usize(b_lean_obj_arg a0) { return lean_unbox_usize(a0); }
LEAN_EXPORT void lean_native_rt_inc(b_lean_obj_arg a0) { lean_inc(a0); }
LEAN_EXPORT void lean_native_rt_dec(lean_obj_arg a0) { lean_dec(a0); }
LEAN_EXPORT void lean_native_rt_inc_ref(b_lean_obj_arg a0) { lean_inc_ref(a0); }
LEAN_EXPORT void lean_native_rt_dec_ref(lean_obj_arg a0) { lean_dec_ref(a0); }
LEAN_EXPORT uint8_t lean_native_rt_is_exclusive_obj(b_lean_obj_arg a0) { return (!lean_is_scalar(a0) && lean_is_exclusive(a0)) ? 1 : 0; }
LEAN_EXPORT unsigned lean_native_rt_obj_tag(b_lean_obj_arg a0) { return lean_obj_tag(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_ctor(unsigned a0, unsigned a1, unsigned a2) { return lean_alloc_ctor(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_reuse_or_alloc_ctor(lean_obj_arg slot, unsigned tag, unsigned num_objs, unsigned scalar_sz) {
    if (!lean_is_scalar(slot) && lean_is_exclusive(slot) && lean_ptr_tag(slot) <= LeanMaxCtorTag &&
        lean_ctor_num_objs(slot) == num_objs && tag <= LeanMaxCtorTag) {
        size_t needed = lean_usize_add_checked(
            lean_usize_add_checked(sizeof(lean_ctor_object), lean_usize_mul_checked(sizeof(void *), num_objs)),
            scalar_sz);
#ifdef LEAN_MIMALLOC
        size_t target_cap = lean_align(needed, LEAN_OBJECT_SIZE_DELTA);
#else
        size_t target_cap = needed;
#endif
        if (lean_object_byte_size(slot) == target_cap) {
            for (unsigned i = 0; i < num_objs; i++) {
                lean_ctor_release(slot, i);
            }
            for (size_t off = needed; off < target_cap; off++) {
                ((unsigned char *)slot)[off] = 0;
            }
            lean_ctor_set_tag(slot, (uint8_t)tag);
            return slot;
        }
    }
    lean_dec(slot);
    return lean_alloc_ctor(tag, num_objs, scalar_sz);
}
LEAN_EXPORT unsigned lean_native_rt_ctor_num_objs(b_lean_obj_arg a0) { return lean_ctor_num_objs(a0); }
LEAN_EXPORT b_lean_obj_res lean_native_rt_ctor_get(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set(b_lean_obj_arg a0, unsigned a1, lean_obj_arg a2) { lean_ctor_set(a0, a1, a2); }
LEAN_EXPORT void lean_native_rt_ctor_set_tag(b_lean_obj_arg a0, uint8_t a1) { lean_ctor_set_tag(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_ctor_get_uint8(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint8(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint8(b_lean_obj_arg a0, unsigned a1, uint8_t a2) { lean_ctor_set_uint8(a0, a1, a2); }
LEAN_EXPORT uint16_t lean_native_rt_ctor_get_uint16(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint16(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint16(b_lean_obj_arg a0, unsigned a1, uint16_t a2) { lean_ctor_set_uint16(a0, a1, a2); }
LEAN_EXPORT uint32_t lean_native_rt_ctor_get_uint32(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint32(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint32(b_lean_obj_arg a0, unsigned a1, uint32_t a2) { lean_ctor_set_uint32(a0, a1, a2); }
LEAN_EXPORT uint64_t lean_native_rt_ctor_get_uint64(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint64(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint64(b_lean_obj_arg a0, unsigned a1, uint64_t a2) { lean_ctor_set_uint64(a0, a1, a2); }
LEAN_EXPORT uint8_t lean_native_rt_ptr_eq(b_lean_obj_arg a0, b_lean_obj_arg a1) { return (lean_ptr_addr(a0) == lean_ptr_addr(a1)) ? 1 : 0; }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_add(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_add(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_eq(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_dec_eq(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_le(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_dec_le(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_get_size(b_lean_obj_arg a0) { return lean_array_get_size(a0); }
LEAN_EXPORT size_t lean_native_rt_array_size(b_lean_obj_arg a0) { return lean_array_size(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_uget(b_lean_obj_arg a0, size_t a1) { return lean_array_uget(a0, a1); }
LEAN_EXPORT b_lean_obj_res lean_native_rt_array_uget_borrowed(b_lean_obj_arg a0, size_t a1) { return lean_array_uget_borrowed(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_to_list(lean_obj_arg a0) { return lean_array_to_list(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_array_with_capacity(b_lean_obj_arg a0) { return lean_mk_empty_array_with_capacity(a0); }

LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_byte_array(lean_obj_arg a0) { return lean_mk_empty_byte_array(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_push(lean_obj_arg a0, uint8_t a1) { return lean_byte_array_push(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_size(lean_obj_arg a0) { return lean_byte_array_size(a0); }
LEAN_EXPORT size_t lean_native_rt_sarray_size(lean_obj_arg a0) { return lean_sarray_size(a0); }
LEAN_EXPORT uint8_t lean_native_rt_byte_array_uget(lean_obj_arg a0, size_t a1) { return lean_byte_array_uget(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_byte_array_get(lean_obj_arg a0, lean_obj_arg a1) { return lean_byte_array_get(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_byte_array_fget(lean_obj_arg a0, lean_obj_arg a1) { return lean_byte_array_fget(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_uset(lean_obj_arg a0, size_t a1, uint8_t a2) { return lean_byte_array_uset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_set(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2) { return lean_byte_array_set(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_fset(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2) { return lean_byte_array_fset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_push(lean_obj_arg a0, lean_obj_arg a1) { return lean_array_push(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_fget(lean_obj_arg a0, lean_obj_arg a1) { return lean_array_fget(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_get(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_get(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_fset(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_fset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_set(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_set(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_uset(lean_obj_arg a0, size_t a1, lean_obj_arg a2) { return lean_array_uset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_pop(lean_obj_arg a0) { return lean_array_pop(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_fswap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_fswap(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_swap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_swap(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_mk_array(lean_obj_arg a0, lean_obj_arg a1) { return lean_mk_array(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_sub(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_sub(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mul(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_mul(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_div(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_div(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mod(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_mod(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_lt(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_dec_lt(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_land(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_land(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lor(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_lor(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lxor(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_lxor(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftl(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_shiftl(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftr(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_shiftr(a0, a1); }
LEAN_EXPORT size_t lean_native_rt_usize_of_nat(lean_obj_arg a0) { return lean_usize_of_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_uint64_to_nat(uint64_t a0) { return lean_uint64_to_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_uint32_to_nat(uint32_t a0) { return lean_uint32_to_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_uint8_to_nat(uint8_t a0) { return lean_uint8_to_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_usize_to_nat(size_t a0) { return lean_usize_to_nat(a0); }
LEAN_EXPORT uint64_t lean_native_rt_uint64_of_nat(lean_obj_arg a0) { return lean_uint64_of_nat(a0); }
LEAN_EXPORT uint32_t lean_native_rt_uint32_of_nat(lean_obj_arg a0) { return lean_uint32_of_nat(a0); }
LEAN_EXPORT uint8_t lean_native_rt_uint8_of_nat(lean_obj_arg a0) { return lean_uint8_of_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_mk_ref(lean_obj_arg a0) { return lean_st_mk_ref(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_get(lean_obj_arg a0) { return lean_st_ref_get(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_swap(lean_obj_arg a0, lean_obj_arg a1) { return lean_st_ref_swap(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_take(lean_obj_arg a0) { return lean_st_ref_take(a0); }
LEAN_EXPORT void lean_native_rt_ctor_set_usize(lean_obj_arg a0, unsigned a1, size_t a2) { lean_ctor_set_usize(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_closure(void* a0, unsigned a1, unsigned a2) { return lean_alloc_closure(a0, a1, a2); }
LEAN_EXPORT void lean_native_rt_closure_set(lean_obj_arg a0, unsigned a1, lean_obj_arg a2) { lean_closure_set(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_1(lean_obj_arg a0, lean_obj_arg a1) { return lean_apply_1(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_2(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_apply_2(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_3(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3) { return lean_apply_3(a0, a1, a2, a3); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_4(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4) { return lean_apply_4(a0, a1, a2, a3, a4); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_5(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5) { return lean_apply_5(a0, a1, a2, a3, a4, a5); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_6(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6) { return lean_apply_6(a0, a1, a2, a3, a4, a5, a6); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_7(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7) { return lean_apply_7(a0, a1, a2, a3, a4, a5, a6, a7); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_8(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8) { return lean_apply_8(a0, a1, a2, a3, a4, a5, a6, a7, a8); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_9(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9) { return lean_apply_9(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_10(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10) { return lean_apply_10(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_11(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11) { return lean_apply_11(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_12(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12) { return lean_apply_12(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_13(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13) { return lean_apply_13(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_14(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14) { return lean_apply_14(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_15(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15) { return lean_apply_15(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_16(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15, lean_obj_arg a16) { return lean_apply_16(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16); }
#ifdef __cplusplus
}
#endif
