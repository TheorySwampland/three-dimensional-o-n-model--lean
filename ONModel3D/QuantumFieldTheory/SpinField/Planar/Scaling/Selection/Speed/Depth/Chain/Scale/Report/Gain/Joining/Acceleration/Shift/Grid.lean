module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Bulk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! All children of the odd cubic block are used. The same
finite flag works at all displacements and at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Filter
open scoped Topology

open QFTInfra.Foundation (Point)
open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace H] (m : Panel h p H U)

local notation "E" => Mass F u

open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (point_mem)
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open scoped RealInnerProductSpace

def position {l : ℕ} (r : ℝ) (i : Grid l) : Point 2 :=
  r • Letter.Period.Magnetic.Report.center i

theorem position_le {l : ℕ} {r : ℝ} (hr : |r| ≤ 1/6) (i : Grid l) :
    ‖position r i‖ ≤ 1/6 := by
  have ht := point_mem i.property
  rw [Metric.mem_closedBall,dist_zero_right] at ht
  rw [position,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hr

variable {m} (w : FiniteRead m)
    (hs : ∀ x y, ⟪m.t x,y⟫ = ⟪x,m.t y⟫)
    (hi : ∀ x y, ⟪m.i x,m.i y⟫ = ⟪x,y⟫)

include w hs hi in
theorem common_flag :
    ∃ W : ℕ → Submodule ℝ U, W 0 = ⊤ ∧ W (Module.finrank ℝ U) = ⊥ ∧
      ∀ z : Point 2, ‖z‖ ≤ 1/6 → ∀ j, ∀ x ∈ W j, x - read m z x ∈ W (j+1) := by
  let _ : FiniteDimensional ℝ U := m.finite
  have hT : (motion m 1).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪motion m 1 x,y⟫ = ⟪x,motion m 1 y⟫
    rw [← hi,← hi x,motion_read,motion_read,pow_one,hs]
  have hI : Function.Injective (motion m 1) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have hh := motion_lower m 1 x
    rw [hx,map_zero,norm_zero,mul_zero] at hh
    exact m.injective ((norm_le_zero_iff.mp hh).trans (map_zero _).symm)
  obtain ⟨W,h₀,hN,hW⟩ := filtration hT hI
  refine ⟨W,h₀,hN,fun z hz => ?_⟩
  let b := F.ratio.val⁻¹
  have hb : b ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(inv_pos.mpr F.ratio.property).le,inv_lt_one_of_one_lt₀ (by nlinarith only [h.fit.protect,h.fit.ratio])⟩
  let p (n : ℕ) := (b^2)^n • z
  have hp (n : ℕ) : ‖p n‖ ≤ 1/6 := by
    rw [show p n = (b^2)^n • z from rfl,norm_smul_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (sq_nonneg _)
      (pow_le_one₀ hb.1 hb.2.le))).trans hz
  have he : p 0 = z := by simp [p]
  rw [← he]
  refine hW (fun n => read m (p n)) ?_ ?_
  · intro n x
    have hu : ‖b • p n‖ ≤ 1/6 := by
      rw [norm_smul_of_nonneg hb.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.2.le).trans (hp n)
    have hh : p (n+1) = b • b • p n := by
      unfold p
      rw [smul_smul,smul_smul,pow_succ',sq]
    rw [hh,pow_two,mul_apply_eq_comp,mul_apply_eq_comp,w.covariance hu,w.covariance (hp n)]
  intro x
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg b)
    (pow_lt_one₀ hb.1 hb.2 two_ne_zero)).smul_const z
  rw [zero_smul] at ht
  simpa only [w.zero,Function.comp_def] using! (w.continuous_read x).tendsto.comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
