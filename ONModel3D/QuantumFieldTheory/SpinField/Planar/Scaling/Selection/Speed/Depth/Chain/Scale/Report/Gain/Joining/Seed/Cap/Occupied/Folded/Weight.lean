module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Table

/-! Divide the physical scalar by the two independent graph prices.
On the priced atoms these two factors cancel exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {r K : ℝ} {f : Graph × Graph → ℝ}

structure Weight (M : Spherical.Projection.Registration.Model F) (r K : ℝ)
    (f : Graph × Graph → ℝ) : Prop where
  measurable : Measurable f
  size : ∀ g h, |f (g,h)| ≤ K * (M.price r g * M.price r h)
  order : ∀ g g' h h', inventory g = inventory g' → inventory h = inventory h' →
    f (g,h) = f (g',h')

namespace Weight

variable (hf : Weight M r K f)

def divide (M : Spherical.Projection.Registration.Model F) (r : ℝ)
    (f : Graph × Graph → ℝ) (z : Graph × Graph) :=
  f z / (M.price r z.1 * M.price r z.2)

include hf in
theorem bound (z : Graph × Graph) : ‖divide M r f z‖ ≤ K := by
  have hp := mul_pos (M.price_pos r z.1) (M.price_pos r z.2)
  rw [divide,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hf.size _ _

def table : Table.Map (Graph × Graph) :=
  Table.ofBound (divide M r f) (hf.measurable.div
    (((M.measurable_price r).comp measurable_fst).mul
      ((M.measurable_price r).comp measurable_snd))) K hf.bound

theorem value (g h : Graph) :
    evaluate hf.table (M.raw r g) (M.raw r h) = f (g,h) := by
  have hp := mul_pos (M.price_pos r g) (M.price_pos r h)
  rw [raw]
  change M.price r g * M.price r h * (f (g,h)/(M.price r g * M.price r h)) = _
  exact mul_div_cancel₀ _ hp.ne'

theorem invariant : Invariant M r hf.table := by
  intro g g' h h' hg hh
  rw [hf.value,hf.value,hf.order g g' h h' hg hh]

def pair : Space M r →ₗ[ℝ] Space M r →ₗ[ℝ] ℝ := read hf.invariant

theorem point (g h : Graph) :
    hf.pair (project M r (M.raw r g)) (project M r (M.raw r h)) = f (g,h) :=
  hf.value g h

theorem cost (hK : 0 ≤ K) (x y : N Graph) :
    ‖hf.pair (project M r x) (project M r y)‖ ≤ ‖x‖ * ‖y‖ * K := by
  exact (read_bound hf.invariant x y).trans
    (mul_le_mul_of_nonneg_left ((Table.norm_le hK).mpr hf.bound)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
