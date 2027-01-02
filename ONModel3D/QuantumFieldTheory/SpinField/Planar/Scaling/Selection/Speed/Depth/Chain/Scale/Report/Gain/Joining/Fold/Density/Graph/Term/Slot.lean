module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cover the cost of the point's own phase by the actual size of its padded diagram. This bound holds on the uncountable space of all centers and radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network MeasureTheory
open Network.Flow (Wide Frame Hulled Sphere Tuning)
open Fold.Time (Margin extent measurable_extent)
open Real (exp log)
open scoped Topology _root_.Ring Classical

variable {κ ι : Type} {F : Frame κ} {δ θ : ℝ}
    {r : ℕ} {o : F.Tables} {α u : Wide}

def compensate (F : Frame κ) (δ : ℝ) (p : Hulled) : ℝ :=
  exp (-(δ * extent F p)) * ((Time.discount F δ) ^ (F.octave p.2.2.val).natAbs)⁻¹

theorem measurable_compensate (F : Frame κ) (δ : ℝ) : Measurable (compensate F δ) := by
  have ht : Measurable (fun p : Hulled => F.octave p.2.2.val) :=
    F.measurable_octave.comp (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
  exact (Real.measurable_exp.comp (measurable_const.mul (measurable_extent F)).neg).mul
    ((measurable_of_countable (fun j : ℤ => ((Time.discount F δ)^j.natAbs)⁻¹)).comp ht)

theorem compensate_le (h : Margin F δ) (p : Hulled) :
    |compensate F δ p| ≤ exp (δ * log F.period) := by
  have ht := h.at_shell 0 0 (x := p.2.2.val) (C := 0) (R := extent F p)
    (by simpa only [Time.Fits,extent,zero_add,Nat.cast_zero,zero_mul,add_zero] using
      Time.fits_pad F p.1 p.2)
  rw [compensate,abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (pow_pos h.unit.1 _))),
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm (exp (δ * extent F p))]
  simpa only [Nat.cast_zero,sub_zero,zero_add,one_mul,pow_zero,mul_one] using ht

def location (α : Wide) (p : ℤ × Hulled × Fin r) :
    Wide × ℤ × Frame.Place r := (α,p.1,p.2.1.1,p.2.1.2,p.2.2)

theorem measurable_location (α : Wide) : Measurable (location (r := r) α) :=
  measurable_const.prodMk (measurable_fst.prodMk
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))

def slot (h : Margin F δ) (α : Wide) :
    Time.Slots (Frame.Place r) →L[ℝ] Layers Hulled r :=
  Flow.pullback (location α) (measurable_location α) (fun p => compensate F δ p.2.1)
    ((measurable_compensate F δ).comp (measurable_fst.comp measurable_snd))
    (Real.exp_pos _).le fun p => compensate_le h p.2.1

theorem slot_apply (h : Margin F δ) (α : Wide) (Z : Time.Slots (Frame.Place r))
    (j : ℤ) (p : Hulled) (i : Fin r) :
    slot h α Z (j,p,i) = compensate F δ p * Z (α,j,p.1,p.2,i) := rfl

def weight (F : Frame κ) (α : Wide) (δ : ℝ) (p : Hulled) :=
  exp (-(δ * extent F p)) / (F.diagram.level α (Flow.pad p.1 p.2))

theorem weight_pos (F : Frame κ) (α : Wide) (δ : ℝ) (p : Hulled) : 0 < weight F α δ p :=
  div_pos (Real.exp_pos _) (Flow.Weight.level_pos ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
