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

#ifdef __cplusplus
}
#endif
