module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw

/-! # Finite transition tables for reading and restoring a record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open Finset Matrix
variable {U V K L I : Type*} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [DecidableEq K] [DecidableEq L]

/-- Conditional output weight, with a fixed output for a null label. -/
def conditional (a : U → K) (p : U → ℝ) (fallback : U) (u : U) (k : K) : ℝ :=
  if mass a p k = 0 then (if u = fallback then 1 else 0)
  else if a u = k then p u / mass a p k else 0

theorem conditional_nonneg (a : U → K) {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (fallback u : U) (k : K) : 0 ≤ conditional a p fallback u k := by
  unfold conditional
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hp u) (mass_nonneg a hp k)
  · exact le_rfl

theorem conditional_sum (a : U → K) (p : U → ℝ) (fallback : U) (k : K) :
    ∑ u, conditional a p fallback u k = 1 := by
  by_cases h : mass a p k = 0
  · simp only [conditional,h,ite_true,Finset.sum_ite_eq',Finset.mem_univ]
  simp only [conditional,h,ite_false]
  rw [← sum_filter]
  change (∑ u ∈ fiber a k, p u / mass a p k) = 1
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h

omit [DecidableEq U] [DecidableEq V] in
private theorem product_fiber (a : U → K) (b : V → L) (k : K) (l : L) :
    fiber (Prod.map a b) (k,l) = fiber a k ×ˢ fiber b l := by
  ext x
  simp only [mem_fiber,Finset.mem_product,Prod.ext_iff]
  rfl

omit [DecidableEq U] [DecidableEq V] in
theorem pushforward (a : U → K) (b : V → L) (p : U × V → ℝ)
    (H : U × V → Matrix I I ℝ) (k : K) (l : L) :
    (∑ u, ∑ v, ((if k = a u then 1 else 0) * (if l = b v then 1 else 0) * p (u,v)) • H (u,v)) =
      weighted (Prod.map a b) p H (k,l) := by
  rw [weighted, product_fiber, sum_product]
  simp only [fiber, sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : a u = k
  · simp only [hu, ite_true]
    apply sum_congr rfl
    intro v _
    by_cases hv : b v = l
    · simp only [hv,ite_true,mul_one,one_mul]
    · simp only [hv,Ne.symm hv,ite_false,mul_zero,zero_mul,zero_smul]
  · simp only [hu,Ne.symm hu,ite_false,zero_mul,zero_smul,sum_const_zero]

omit [DecidableEq U] [DecidableEq V] in
private theorem weighted_null (a : U → K) (b : V → L) {pu : U → ℝ} {pv : V → ℝ}
    {p r : U × V → ℝ} (hu : ∀ u, 0 ≤ pu u) (hv : ∀ v, 0 ≤ pv v)
    (hr : ∀ x, p x = pu x.1 * pv x.2 * r x) (H : U × V → Matrix I I ℝ) {k : K} {l : L}
    (h : mass a pu k = 0 ∨ mass b pv l = 0) :
    weighted (Prod.map a b) p H (k,l) = 0 := by
  unfold weighted
  apply sum_eq_zero
  intro x hx
  have he' : Prod.map a b x = (k,l) := mem_fiber.mp hx
  have he : a x.1 = k ∧ b x.2 = l := Prod.mk.inj he'
  rcases h with h | h
  · rw [hr, weight_eq_zero hu h he.1, zero_mul, zero_mul, zero_smul]
  · rw [hr, weight_eq_zero hv h he.2, mul_zero, zero_mul, zero_smul]

theorem restore [Fintype K] [Fintype L] (a : U → K) (b : V → L)
    {pu : U → ℝ} {pv : V → ℝ} {p r : U × V → ℝ}
    (hu : ∀ u, 0 ≤ pu u) (hv : ∀ v, 0 ≤ pv v)
    (hr : ∀ x, p x = pu x.1 * pv x.2 * r x)
    (H : U × V → Matrix I I ℝ) (u₀ : U) (v₀ : V) (x : U × V) :
    (∑ k, ∑ l, (conditional a pu u₀ x.1 k * conditional b pv v₀ x.2 l) •
      weighted (Prod.map a b) p H (k,l)) =
      ((pu x.1 / mass a pu (a x.1)) * (pv x.2 / mass b pv (b x.2))) •
        weighted (Prod.map a b) p H (a x.1,b x.2) := by
  have h (k : K) (l : L) :
      (conditional a pu u₀ x.1 k * conditional b pv v₀ x.2 l) • weighted (Prod.map a b) p H (k,l) =
        ((if a x.1 = k then pu x.1 / mass a pu k else 0) *
          (if b x.2 = l then pv x.2 / mass b pv l else 0)) •
            weighted (Prod.map a b) p H (k,l) := by
    by_cases hk : mass a pu k = 0
    · simp only [weighted_null a b hu hv hr H (Or.inl hk), smul_zero]
    by_cases hl : mass b pv l = 0
    · simp only [weighted_null a b hu hv hr H (Or.inr hl), smul_zero]
    simp only [conditional,hk,hl,ite_false]
  simp_rw [h]
  rw [sum_eq_single (a x.1)]
  · rw [sum_eq_single (b x.2)]
    · simp only [ite_true]
    · intro l _ hl
      simp only [Ne.symm hl,ite_false,mul_zero,zero_smul]
    · simp
  · intro k _ hk
    simp only [Ne.symm hk,ite_false,zero_mul,zero_smul,sum_const_zero]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
