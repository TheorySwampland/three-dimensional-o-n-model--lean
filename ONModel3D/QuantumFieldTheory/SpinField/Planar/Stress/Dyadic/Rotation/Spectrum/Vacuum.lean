module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Cut
public import Mathlib.Topology.UniformSpace.Dini

/-! # Fixed vectors are supported where the heat multiplier is one -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vanishes_on_fixed (π : Cone.Rep K H) {w f : C(K, ℂ)}
    {v : H} (hv : π w v = v) (hw : ∀ z, ‖w z‖ ≤ 1)
    (hf : ∀ z, ‖w z‖ = 1 → f z = 0) : π f v = 0 := by
  let F : ℕ → C(K, ℝ) := fun n => ⟨fun z => ‖f z‖ * ‖w z‖^n, by fun_prop⟩
  have hm : Antitone F := by
    intro n m hnm z
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) (hw z) hnm) (norm_nonneg _)
  have ht : Tendsto F atTop (𝓝 0) := by
    apply ContinuousMap.tendsto_of_antitone_of_pointwise hm
    intro z
    change Tendsto (fun n : ℕ => ‖f z‖ * ‖w z‖^n) atTop (𝓝 0)
    rcases (hw z).eq_or_lt with h | h
    · simp [hf z h]
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).const_mul
      ‖f z‖
  have he (n : ℕ) : π (f * w^n) v = π f v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, map_mul, mul_apply_eq_comp, hv, ih]
  have hu : Tendsto (fun n => ‖F n‖ * ‖v‖) atTop (𝓝 0) := by
    simpa using ht.norm.mul_const ‖v‖
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' hu fun n => ?_
  rw [← he n]
  refine ((π _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((NonUnitalStarAlgHom.norm_apply_le π _).trans ?_) (norm_nonneg _))
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z => ?_
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul, norm_pow]
  exact (le_abs_self (F n z)).trans ((Real.norm_eq_abs _).ge.trans ((F n).norm_coe_le_norm z))

variable {ν : Grid.Law} {t j k : Fin 3} {L : Layer ν t H} {C R : ℝ}
    {D : Cone.Modes K C R} {π : Cone.Rep K H}

theorem Cut.transfer_vac (h : Cut L j k D π) (z a b c : ℂ) :
    D.transfer π z a b c L.vac = L.vac := by
  have hw (p : K) : ‖D.weight 1 p‖ = Real.exp (-(D.energy p)) := by
    simp only [Cone.Modes.weight, Nat.cast_one, one_mul, ContinuousMap.coe_mk,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hu (p : K) : ‖D.weight 1 p‖ ≤ 1 := by
    rw [hw, Real.exp_le_one_iff, neg_nonpos]
    exact (D.lowP p).1
  have hf (p : K) (hp : ‖D.weight 1 p‖ = 1) :
      (D.symbol z a b c - 1) p = 0 := by
    rw [hw, Real.exp_eq_one_iff, neg_eq_zero] at hp
    have hx := (D.lowP p).2.2
    have hy := (D.lowQ p).2.2
    rw [hp, mul_zero, abs_nonpos_iff] at hx hy
    simp [Cone.Modes.symbol, Cone.multiplier, hp, hx, hy]
  have he := vanishes_on_fixed π (v := L.vac) (w := D.weight 1) (h.heat_vac 1) hu hf
  rw [map_sub, sub_apply, h.vac, sub_eq_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
