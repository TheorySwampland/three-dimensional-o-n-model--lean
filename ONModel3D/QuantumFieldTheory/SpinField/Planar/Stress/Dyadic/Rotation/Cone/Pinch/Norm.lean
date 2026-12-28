module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Definition
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # From diagonal powers on generating vectors to the operator norm -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : H →L[ℂ] H} {v : H} {r d : ℝ}

theorem even_power (h : IsSelfAdjoint B) (v : H) (k : ℕ) :
    ‖⟪v, (B^(2*k)) v⟫_ℂ‖ = ‖(B^k) v‖^2 := by
  have h' : IsSelfAdjoint (B^k) := h.pow k
  have hi := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h'
  rw [two_mul, pow_add]
  change ‖⟪v,(B^k) ((B^k) v)⟫_ℂ‖ = _
  have he : ⟪(B^k) v, (B^k) v⟫_ℂ = ⟪v, (B^k) ((B^k) v)⟫_ℂ := hi _ _
  rw [← he, inner_self_eq_norm_sq_to_K, norm_pow]
  simp

private theorem convex_power (h : IsSelfAdjoint B) (v : H) (n : ℕ) :
    ‖(B^(n+1)) v‖^2 ≤ ‖(B^n) v‖ * ‖(B^(n+2)) v‖ := by
  have he : ⟪(B^n) v,(B^(n+2)) v⟫_ℂ = ⟪(B^(n+1)) v,(B^(n+1)) v⟫_ℂ := by
    rw [pow_succ' B (n+1)]
    have hi := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h
    exact (hi ((B^n) v) ((B^(n+1)) v)).symm.trans (by rw [pow_succ' B n]; rfl)
  have hh := norm_inner_le_norm (𝕜 := ℂ) ((B^n) v) ((B^(n+2)) v)
  rw [he, inner_self_eq_norm_sq_to_K, norm_pow] at hh
  simpa using hh

def Decays (B : H →L[ℂ] H) (r : ℝ) (v : H) : Prop :=
  Tendsto (fun n : ℕ => ‖(B^n) v‖ / r^n) atTop (𝓝 0)

theorem Decays.bound (hv : Decays B r v) (h : IsSelfAdjoint B) (hr : 0 < r) :
    ‖B v‖ ≤ r * ‖v‖ := by
  by_contra! hc
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr (by intro he; simp [he] at hc)
  let u := fun n : ℕ => ‖(B^n) v‖
  have step (n : ℕ) : 0 < u n ∧ r * u n ≤ u (n+1) := by
    induction n with
    | zero => simpa [u] using And.intro hpos hc.le
    | succ n ih =>
      have ha : 0 < u (n+1) := (mul_pos hr ih.1).trans_le ih.2
      refine ⟨ha, le_of_mul_le_mul_left ?_ ih.1⟩
      have hb : u (n+1)^2 ≤ u n * u (n+2) := convex_power h v n
      linarith only [hb, mul_le_mul_of_nonneg_right ih.2 ha.le]
  have hl (n : ℕ) : r ^ n * ‖v‖ ≤ u n := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hr.le).trans (step n).2
  exact hpos.not_ge (ge_of_tendsto hv (Eventually.of_forall fun n =>
    (le_div_iff₀ (pow_pos hr _)).mpr ((mul_comm _ _).le.trans (hl n))))

omit [CompleteSpace H] in
private theorem decay_span {ι : Type*} {V : ι → H} (h : ∀ a, Decays B r (V a))
    (hr : 0 < r) (hx : v ∈ Submodule.span ℂ (Set.range V)) : Decays B r v := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact h a
  | zero => simp [Decays]
  | add u v _ _ hu hv =>
    unfold Decays at *
    have ht := hu.add hv
    rw [zero_add] at ht
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) ht
    rw [map_add, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  | smul c v _ hv =>
    unfold Decays at *
    simpa only [map_smul, norm_smul, ← mul_div_assoc, mul_zero] using hv.const_mul ‖c‖

/-- Testing on a total family suffices. The generating set itself need
not be a linear space or contain sums of its elements. -/
theorem norm_le_of_decay {ι : Type*} {V : ι → H} (h : IsSelfAdjoint B)
    (hd : Dense (Submodule.span ℂ (Set.range V) : Set H))
    (hd' : 0 ≤ d) (hv : ∀ a, ∀ r > d, Decays B r (V a)) : ‖B‖ ≤ d := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hp := hd'.trans_lt hr
  refine B.opNorm_le_bound hp.le fun v => ?_
  have hc : IsClosed {u : H | ‖B u‖ ≤ r * ‖u‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact ((hc.closure_subset_iff (s := (Submodule.span ℂ (Set.range V) : Set H))).mpr
    (fun _ hx => (decay_span (fun a => hv a r hr) hp hx).bound h hp)) (hd v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end
