module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Read

/-! Convolution against an arbitrary finite-algebra reading. The
operator coefficient carries the shift of the scalar functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice

open Module MvPowerSeries Reference.Action Reference.Action.Series Finset IsLocalRing
open UniqueCFT.Rigidity.Arc (Jet read_box)

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [CommRing B] [Algebra ℝ B]
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] B) {M n : ℕ}
    (ht : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)

variable (T : Module.End (MvPowerSeries ι ℝ) (Series ι E))

omit [DecidableEq ι] in
theorem box_down {a d : ι →₀ ℕ} (hd : d ∈ Jet.box ι M) (ha : a ≤ d) :
    a ∈ Jet.box ι M := by
  classical
  exact mem_Iic.mpr (ha.trans (mem_Iic.mp hd))

theorem truncated (x : Series ι E) (J : Dual ℝ E) (d : ι →₀ ℕ) (hd : d ∈ Jet.box ι M) :
    coeff d (evaluate J (T x)) =
      coeff d (∑ b ∈ Jet.box ι M,
        monomial b (1:ℝ) * evaluate (J.comp (Shift.piece T b)) x) := by
  rw [evaluate_coeff,Shift.expansion,map_sum,map_sum]
  simp only [coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have he : a.1 ∈ Jet.box ι M :=
    box_down hd ((le_add_of_nonneg_right (show 0 ≤ a.2 from bot_le)).trans_eq
      (mem_antidiagonal.mp ha))
  rw [sum_eq_single_of_mem a.1 he]
  · rw [coeff_monomial_same,one_mul,evaluate_coeff,LinearMap.comp_apply]
  intro b _ hb
  rw [coeff_monomial_ne hb.symm,zero_mul]

include ht in
theorem scalar (x : Series ι E) (J : Dual ℝ E) :
    φ (evaluate J (T x)) =
      ∑ b ∈ Jet.box ι M,
        φ (monomial b 1) * φ (evaluate (J.comp (Shift.piece T b)) x) := by
  have hs : φ (evaluate J (T x)) =
      φ (∑ b ∈ Jet.box ι M, monomial b 1 * evaluate (J.comp (Shift.piece T b)) x) := by
    rw [read_box φ ht,read_box φ ht]
    exact sum_congr rfl fun d hd => by rw [truncated T x J d hd]
  simpa only [map_sum,map_mul] using hs

include ht in
theorem convolution (x : Series ι E) (L : Dual ℝ B) :
    read φ M L (T x) =
      ∑ a ∈ Jet.box ι M, Shift.piece T a (read φ M (move L (φ (monomial a 1))) x) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro J
  rw [map_sub,dual φ ht,scalar φ ht,map_sum,map_sum,sub_eq_zero]
  refine sum_congr rfl fun d _ => ?_
  rw [← LinearMap.comp_apply,dual φ ht,move_apply]

omit [DecidableEq ι] in
include ht in
theorem zero_vector {L : Dual ℝ B} (hl : Order φ 0 L) (x : Series ι E) :
    read φ M L x = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro J
  rw [dual φ ht]
  exact order_zero φ hl _

include ht in
theorem leading (L : Dual ℝ B) (f : MvPowerSeries ι ℝ) (x : Series ι E)
    (h : ∀ g, constantCoeff g = 0 → move L (φ g) (φ f) = 0) :
    read φ M L (f • x) = L (φ f) • term 0 x := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro J
  have hv : constantCoeff (evaluate J x - C (J (term 0 x))) = 0 := by
    rw [map_sub,constantCoeff_C,← coeff_zero_eq_constantCoeff_apply,evaluate_coeff,sub_self]
  have he := h _ hv
  rw [move_apply,map_sub,sub_mul,map_sub,sub_eq_zero,c_eq_algebraMap,AlgHom.commutes,
    ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm] at he
  rw [map_sub,dual φ ht,evaluate_smul,map_mul,map_smul,smul_eq_mul,sub_eq_zero]
  exact he.trans (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice
end
