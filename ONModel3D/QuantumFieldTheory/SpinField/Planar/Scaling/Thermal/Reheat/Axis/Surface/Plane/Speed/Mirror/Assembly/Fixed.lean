module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly.Block

/-! Apply the two-sided mirror test to every normalized reading,
its adjoint and the identity on the thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Equator.Plane (Bit block mem_block place)
open Equator.Plane.Bridge (Row area)
open Recovery.Plane.Sheet.Mirror (Gate gate reflection half)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae project bounded_memLp)
open Recovery.Plane.Sheet.Mirror.Assembly (Entry pairIndex pairGate pairMatrix pair_entry)
open Recovery.Plane.Sheet.Mirror.Support (separated_lower separated_upper norm_conjugateMatrix
  reflected reflectGate conjugateMatrix)
open UniqueCFT.Entropy
open Time (Inserts)
open scoped Matrix.Norms.L2Operator

variable {s : Finset Bit}

variable (β : Band)

attribute [local irreducible] Edge.digit

set_option maxHeartbeats 900000 in
/-- The fixed-support operator, divided by its positive matrix bound,
admits a reflected contraction across the displaced mirror. -/
def tested_fixed {B : Finset Sweep.Site} {K : ℝ} {T : Whole β →L[ℂ] Whole β}
    (hT : Edge.Fixed β B K T) (hK : 0 < K) (b : Bool) {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    (h : ∀ x ∈ B, if b then m + 1 ≤ place x j else place x j ≤ m - 1) :
    Time.Tested β b j m ((K : ℂ)⁻¹ • T) := by
  let d : ℕ := hT.choose
  let M : Matrix (Row (block d B)) (Row (block d B)) ℂ := hT.choose_spec.choose
  have hM : ‖M‖ ≤ K ∧ Edge.digit β (block d B) M = T := hT.choose_spec.choose_spec
  have hc : ‖(K : ℂ)⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
    exact (mul_le_mul_of_nonneg_left hM.1 (inv_nonneg.mpr hK.le)).trans_eq
      (inv_mul_cancel₀ hK.ne')
  have hside : ∀ u ∈ area (block d B), if b then m + 1 ≤ u j else u j ≤ m - 1 := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact h i.1 (mem_block.mp hi).1
  rw [← hM.2, ← Edge.digit_smul]
  exact tested β _ hc b hj m hside

set_option maxHeartbeats 900000 in
/-- The adjoint of a normalized fixed-support operator admits the same
reflection test on its original side of the mirror. -/
def tested_fixed_star {B : Finset Sweep.Site} {K : ℝ} {T : Whole β →L[ℂ] Whole β}
    (hT : Edge.Fixed β B K T) (hK : 0 < K) (b : Bool) {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    (h : ∀ x ∈ B, if b then m + 1 ≤ place x j else place x j ≤ m - 1) :
    Time.Tested β b j m (star ((K : ℂ)⁻¹ • T)) := by
  have hstar : Edge.Fixed β B K (star T) := by
    obtain ⟨d, M, hM, rfl⟩ := hT
    exact ⟨d, star M, (norm_star M).trans_le hM, Edge.digit_star β _ M⟩
  have hc : star ((K : ℂ)⁻¹) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [star_smul, hc]
  exact tested_fixed β hstar hK b hj m h

set_option maxHeartbeats 900000 in
/-- The identity has a tested block with empty spatial support. -/
def tested_one (b : Bool) {j : Fin 3} (hj : j ≠ 0) (m : ℤ) :
    Time.Tested β b j m (1 : Whole β →L[ℂ] Whole β) := by
  have hone : Edge.Fixed β ∅ 1 (1 : Whole β →L[ℂ] Whole β) := by
    refine ⟨0, 1, ?_, ?_⟩
    · exact norm_one.le
    · exact Edge.digit_one β _
  simpa only [Complex.ofReal_one, inv_one, one_smul] using
    tested_fixed β hone zero_lt_one b hj m (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly
end
