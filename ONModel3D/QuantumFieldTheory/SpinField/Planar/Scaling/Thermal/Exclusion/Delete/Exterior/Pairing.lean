module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition

/-! Rescale the limiting pairing before sending the endpoint to
infinity. Neither the lattice index nor the point width needs to
be chosen uniformly in the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Stress.Fixed (prediction_smul)
variable {X : ι → Observable} {P : ℝ × κ × ι → Wall.Pair} {D : ℝ}

def test (X : ι → Observable) (P : ℝ × κ × ι → Wall.Pair) (z : ℝ × κ × ι) : ℝ :=
  ∫ σ, X z.2.2 σ * (P z).Y σ ∂vacuum

theorem Probe.divide (hD : 0 < D)
    (h : ∀ᶠ j in l, IsBoundedObservable (X j) ∧
      DependsOn (X j) (box ⌊s * N j⌋₊ : Set Site) ∧ prediction (X j) ⌊s * N j⌋₊ ≤ D) :
    Probe l N s (fun j => D⁻¹ • X j) := by
  filter_upwards [h] with j hj
  refine ⟨hj.1.smul D⁻¹,fun _ _ he => congrArg (D⁻¹ * ·) (hj.2.1 he),?_⟩
  rw [prediction_smul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD,mul_one]
  exact hj.2.2

/-- The positive distance powers cancel in the point limit. -/
theorem Decay.normalized (h : Decay l m N V d C L) (hs : 0 < s)
    (hx : Probe l N s X) {y : ℝ} (hy : 0 < y) (hL : L * s < y) :
    ∃ G : ℝ, Tendsto (fun z => y ^ (2 * d) * pairing X V y z) (m.curry l) (𝓝 G) ∧
      |G| ≤ C * s ^ d := by
  obtain ⟨F,hF,hu⟩ := h.bound s hs X hx y hy hL
  refine ⟨_,hF.const_mul _,?_⟩
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hy _)]
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hy _).le).trans_eq ?_
  rw [mul_left_comm,Real.rpow_neg hy.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hy _).ne',mul_one]

theorem Decay.eventual (h : Decay l m N V d C L) (hs : 0 < s)
    (hx : Probe l N s X) (hy : Represents l m V d P) {A : ℝ} (hA : C < A) :
    ∀ᶠ z in limits l m, |test X P z| ≤ A * s ^ d := by
  have hl : ∀ᶠ z in limits l m,
      |z.1 ^ (2 * d) * pairing X V z.1 z.2| ≤ A * s ^ d := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (L * s)] with y h₁ h₂
    obtain ⟨G,hg,hu⟩ := h.normalized hs hx h₁ h₂
    exact hg.abs.eventually_le_const (hu.trans_lt (mul_lt_mul_of_pos_right hA
      (Real.rpow_pos_of_pos hs _)))
  filter_upwards [hl,hy] with z hz he
  have htest : test X P z = z.1 ^ (2 * d) * pairing X V z.1 z.2 := by
    unfold test pairing
    simp_rw [he,mul_left_comm (X _ _),integral_const_mul]
  rwa [htest]

theorem Decay.estimate (h : Decay l m N V d C L) (hs : 0 < s)
    (hy : Represents l m V d P) (hD : 0 < D)
    (hx : ∀ᶠ j in l, IsBoundedObservable (X j) ∧
      DependsOn (X j) (box ⌊s * N j⌋₊ : Set Site) ∧ prediction (X j) ⌊s * N j⌋₊ ≤ D) :
    ∀ᶠ z in limits l m, |test X P z| ≤ D * (C + 1) * s ^ d := by
  have hu := h.eventual hs (Probe.divide hD hx) hy (lt_add_one C)
  filter_upwards [hu] with z hz
  have he : test (fun j => D⁻¹ • X j) P z = D⁻¹ * test X P z := by
    simp only [test,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD,← mul_assoc] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
