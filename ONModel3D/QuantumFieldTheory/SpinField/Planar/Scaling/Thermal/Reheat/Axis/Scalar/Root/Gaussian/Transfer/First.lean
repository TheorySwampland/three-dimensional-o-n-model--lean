module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import Mathlib.Tactic.Linarith

/-! The free-reference first moment at a prescribed exponent
passes to the full row even above the dimension threshold for the
spatial moment iteration. Only the inner wall is compared. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Infrared.Panel.White
open Tower (Cost First Local)
open Tower.Scale (decay decay_ratio)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A : Cost} {r R n : ℕ} {p q K : ℝ}

theorem ratio (hr : 1 ≤ r) (hn : 1 ≤ n) :
    decay p n / decay p r = ((r:ℝ)/n)^p := by
  rw [decay_ratio hr hn,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]

theorem weaken (hr : 1 ≤ r) (hK : 1 ≤ K) (hp : q ≤ p) (hf : First b A (decay p) K r R) :
    First b A (decay q) K r R := by
  intro n o x hn hn' hx
  refine (hf hn hn' hx).trans ?_
  rw [mul_div_assoc,mul_div_assoc,decay_ratio hr (by omega : 1 ≤ n),
    decay_ratio hr (by omega : 1 ≤ n)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
  exact Real.rpow_le_rpow_of_exponent_le
    ((one_le_div (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast (show r ≤ n by omega)))
    (neg_le_neg hp)

private theorem shrink (h : Local b A) (hn : n ≤ R) :
    (∫ σ, A (box R) (box r) σ ∂(XY.freeState b).toMeasure) ≤
      ∫ σ, A (box n) (box r) σ ∂(XY.freeState b).toMeasure := by
  have hi := (h.continuous (box n) (box r)).integrable_of_hasCompactSupport
    (μ := (XY.freeState b).toMeasure) (.of_compactSpace _)
  have hb := XY.freeState_gibbs b
  rw [integral_update_of_gibbs hb (box R) hi]
  exact integral_mono ((h.continuous _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_update_of_gibbs hb _ hi) (h.compare (Cut.box_subset hn))

theorem full (ht : Current.BoundedTwist) (hp : 0 ≤ p) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b : Length.Band} {A : Cost} {r R : ℕ},
      Local b A → 1 ≤ r → 4*r ≤ R → First b A (decay p) K r R →
      (∫ σ, A (box R) (box r) σ ∂(XY.freeState b).toMeasure) ≤ C * ((r:ℝ)/R)^p := by
  obtain ⟨M,hM,hd⟩ := Spatial.Reference.domination ht
  refine ⟨M*K*3^p,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hK)
    (Real.one_le_rpow (by norm_num) hp),?_⟩
  intro b A r R h hr hR hf
  let n := R/2
  have hn : 2*r ≤ n := by unfold n; omega
  have hs : R ≤ 3*n := by unfold n; omega
  have hl : 2*n ≤ R := by unfold n; omega
  have hx : (0:Site) ∈ move 0 (box n) := by
    rw [Tower.centered]
    exact mem_box_norm.mpr (by simp)
  have hh := hf hn (by omega : n ≤ R) hx
  rw [Tower.centered,Tower.centered,mul_div_assoc,ratio hr (by omega : 1 ≤ n)] at hh
  have hm := hd b 0 n (by omega) (A (box (2*n)) (box r))
    (h.continuous _ _) (h.nonneg _ _)
  rw [Tower.centered] at hm
  have hw : DependsOn (A (box (2*n)) (box r)) (box (32*n) : Set Site) := by
    apply (h.wall (Cut.box_subset (by omega : r ≤ 2*n))).mono
    intro x hx
    exact (Cut.box_subset (by omega : 2*n+1 ≤ 32*n))
      (Activation.neighborhood_box _ (Finset.mem_sdiff.mp hx).1)
  refine (shrink h hl).trans ((hm hw).trans
    ((mul_le_mul_of_nonneg_left hh (zero_le_one.trans hM)).trans ?_))
  have hv : (r:ℝ) / n ≤ 3 * ((r:ℝ) / R) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))
      (Nat.cast_pos.mpr (by omega : 0 < R))]
    have ht : (R:ℝ) ≤ 3*n := by exact_mod_cast hs
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r)).trans_eq (by ring)
  have hy := Real.rpow_le_rpow (by positivity) hv hp
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)] at hy
  rw [← mul_assoc,mul_assoc (M*K)]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer
