module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Price
import Mathlib.Tactic.Positivity

/-! A measurable annulus kernel with its physical volume bound. The same point is used for the density placement and the compensating diagram weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Rooted Hulled)
open Time (Fits Enclosed Margin height rootHeight extent)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {z : Rooted}
    {j : ℕ} {y : Point 2} {δ : ℝ}

open Flow.Room (Ample ClearAt)

theorem measurable_region (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) :
    MeasurableSet (region F N z j) :=
  (measurable_const.prodMk measurable_id) (F.measurableSet_shells N)

theorem measurable_hull (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) :
    Measurable (hull F N z j) :=
  measurable_const.prodMk ((F.measurable_around N.fine).comp
    (measurable_const.prodMk measurable_id))

def kernel (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) (p : Unit × Point 2) : ℝ :=
  F.grain N.fine (F.husk N) (F.shells N) (((z,j),(0 : Fin 1)),p.2)

theorem measurable_kernel (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) :
    Measurable (kernel F N z j) :=
  (F.measurable_grain N.fine (F.measurable_husk N) (F.measurableSet_shells N)).comp
    (measurable_const.prodMk measurable_snd)

theorem kernel_zero (hy : y ∉ region F N z j) : kernel F N z j ((),y) = 0 := by
  rw [kernel,Frame.grain,Set.indicator_of_notMem (show ((z,j),y) ∉ F.shells N from hy)]

theorem kernel_eq (hy : y ∈ region F N z j) :
    kernel F N z j ((),y) = ((hull F N z j y).2.2.val^3)⁻¹ := by
  rw [kernel,Frame.grain,Set.indicator_of_mem (show ((z,j),y) ∈ F.shells N from hy)]
  rfl

def tax (F : Frame κ) (N : Tuning κ) (α : Wide) (δ : ℝ) (z : Rooted) (j : ℕ) (y : Point 2) :=
  let p := hull F N z j y
  F.puff j * exp (δ * extent F p) * F.diagram.level α (Flow.pad p.1 p.2)

theorem measurable_tax (F : Frame κ) (N : Tuning κ) (α : Wide) (δ : ℝ) (z : Rooted) (j : ℕ) :
    Measurable (tax F N α δ z j) := by
  have hm := measurable_hull F N z j
  exact (measurable_const.mul ((measurable_const.mul
    ((Time.measurable_extent F).comp hm)).exp)).mul
      (F.diagram.measurable_level.comp (measurable_const.prodMk
        (Flow.measurable_pad.comp hm)))

variable (a : Ample F N F.bound) (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (hc : ClearAt F z.1 z.2.1) (hd : Margin F δ)

include a hf hp hc

theorem fair (j : ℕ) (p : Unit) :
    Flow.Fair volume (kernel F N z j) (fun _ => 1) F.bound p :=
  ((a.halo hf hp hc z.2.2 j).mass (present F N z j)).fair (f := fun _ => 1) (0 : Fin 1)

theorem kernel_integrable (j : ℕ) (p : Unit) :
    Integrable (fun y => kernel F N z j (p,y)) volume :=
  (fair a hf hp hc j p).integrable (measurable_kernel ..)

theorem kernel_mass (j : ℕ) (p : Unit) :
    ∫ y, |kernel F N z j (p,y)| ≤ F.bound := by
  have hi := kernel_integrable a hf hp hc j p
  simp only [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
  have hm := fair a hf hp hc j p
  rw [Flow.Fair,mul_one] at hm
  exact ENNReal.toReal_le_of_le_ofReal F.bound_nonneg hm

include hd

theorem tax_bound (α : Wide) (j : ℕ) (y : Point 2) :
    |(region F N z j).indicator (tax F N α δ z j) y| ≤ price F N α δ z * (3/2)^j := by
  by_cases hy : y ∈ region F N z j
  · rw [Set.indicator_of_mem hy]
    unfold tax
    dsimp only
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (F.diagram.level_pos ..)]
    exact weight_le α a hf hp hc hd hy
  rw [Set.indicator_of_notMem hy,abs_zero]
  exact mul_nonneg (price_nonneg ..) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
