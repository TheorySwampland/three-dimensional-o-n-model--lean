module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral

/-! A test against a position-dependent image of a local graph is a scalar integral. The construction works for signed coefficients and avoids any norm-measurability requirement on moving point masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}

variable {C : ℝ}

structure Image (F : Frame κ) (u r : ℝ) (X : Finset Site) (b C : ℝ) where
  action : Fiber F u r X → Space → Fiber F u r X
  weight : Fiber F u r X → Space → ℝ
  measurable_action : Measurable (fun p : Fiber F u r X × Space => action p.1 p.2)
  measurable_weight : Measurable (fun p : Fiber F u r X × Space => weight p.1 p.2)
  pos : 0 < r
  small : b ≤ 2
  lower : 0 < b
  nonneg : 0 ≤ C
  major : ∀ w z, |weight w z| ≤ inverse b w.val z * C
  support : ∀ w z, z ∈ region r X → weight w z ≠ 0 →
    ∀ Y ⊆ X, Carrier F u r Y w.val → Carrier F u r (insert (site r z) Y) (action w z).val

namespace Image

variable (P : Image F u r X b C)

def result (w : Fiber F u r X) (z : Space) := (site r z,P.action w z)

theorem result_measurable :
    Measurable fun p : Fiber F u r X × Space => P.result p.1 p.2 :=
  ((site_measurable _).comp measurable_snd).prodMk P.measurable_action

theorem integrable_weight (w : Fiber F u r X) : IntegrableOn (P.weight w) (region r X) := by
  have h := (inverse_integrable P.lower P.small w.val (region_finite P.pos X)).mul_const C
  refine h.mono' (P.measurable_weight.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact P.major w z

def run (w : Fiber F u r X) : N (Site × Fiber F u r X) :=
  N.weighted (P.integrable_weight w) (P.result w)
    (P.result_measurable.comp (measurable_const.prodMk measurable_id))

theorem eval (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (P.run w) f = ∫ z in region r X, P.weight w z * f (P.result w z) :=
  N.eval_weighted _ _ _ _

theorem test (f : Table.Map (Site × Fiber F u r X)) :
    Measurable fun w => N.eval _ (P.run w) f := by
  simp only [P.eval]
  exact (P.measurable_weight.mul ((Table.measurable f).comp P.result_measurable)).stronglyMeasurable.integral_prod_right'.measurable

end Image

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
