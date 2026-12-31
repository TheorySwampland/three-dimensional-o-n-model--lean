module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Slice

/-! The powerset of selected positions moves by a cardinality preserving
bijection. Each summand uses the same assignment on both parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

open Finset
open Acceleration.Start (Source)
variable {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0})

variable (v : V) {c : ↥X → A} {c' : ↥Y → A} (e : Register.shift z X = Y)
    (hv : ∀ x a, J (z+x) a v = J x a v) (hu : ∀ x a, U (z+x) a = U x a)
    (hc : ∀ i : ↥X, ∀ j : ↥Y, j.val = z+i.val → c' j = c i)
include hv hu hc

theorem polynomial_slide (l : ℕ) :
    polynomial S J U c' l (fun _ => v) = transmit e (polynomial S J U c l (fun _ => v)) := by
  rw [polynomial,polynomial,_root_.sum_apply,_root_.sum_apply,map_sum]
  symm
  refine Fintype.sum_equiv (Register.slice e l) _ _ fun i => ?_
  have hx := mem_powersetCard.mp i.property
  have hy := mem_powersetCard.mp ((Register.slice e l) i).property
  have hf : Register.shift z i.val = (Register.slice e l i).val := rfl
  change transmit e (stamp F u r X i.val (assigned S J U hx.1 hx.2 c (fun _ => v))) =
    stamp F u r Y _ (assigned S J U hy.1 hy.2 c' (fun _ => v))
  rw [assigned_slide S J U v e hf hx.1 hy.1 hx.2 hy.2 hv hu hc,stamp_slide e hf]

theorem initial_slide (l m : ℕ) :
    initial S J U c' l m (fun _ => v) = transmit e (initial S J U c l m (fun _ => v)) := by
  unfold initial
  split
  · exact polynomial_slide S J U v e hv hu hc l
  exact (map_zero _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
