module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Sparse
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Regular

/-! Sparse diagonal events are finite counts of measurable inequalities.
The same diagonal readings select the representatives at every threshold. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost

open Resistance.Geometry (Sparse rep)
open Sign (conduct)

theorem measurable_sparse {Ω : Type} [MeasurableSpace Ω] {X : Ω → Site → ℝ}
    (hm : ∀ u, Measurable fun σ => X σ u) (H : ℕ) (a : ℝ) :
    MeasurableSet {σ | Sparse H (X σ) a} := by
  have hc : Measurable (fun σ => ∑ u ∈ box (5*H), if X σ u < a then (1:ℕ) else 0) :=
    Finset.measurable_sum _ fun u _ =>
      Measurable.ite (measurableSet_lt (hm u) measurable_const) measurable_const measurable_const
  have he : Measurable (fun σ => ((box (5*H)).filter fun u => X σ u < a).card) := by
    simpa only [Finset.sum_boole,Nat.cast_id] using hc
  exact measurableSet_lt he measurable_const

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

theorem measurable_event (N : ℕ+) (β h : ℝ) (p : Site →+ T) (i : T) (H : ℕ) (a : ℝ) :
    MeasurableSet {σ : T → Spin N |
      Sparse H (fun u => conduct β p h σ (i + p u) (i + p u)) a} :=
  measurable_sparse (X := fun σ u => conduct β p h σ (i+p u) (i+p u))
    (fun _ => (Sign.continuous_conduct _ _).measurable) H a

theorem measurable_position (N : ℕ+) (β h : ℝ) (p : Site →+ T) (H : ℕ) (i j : T) :
    MeasurableSet {σ : T → Spin N |
      i + p (rep H (fun u => conduct β p h σ (i+p u) (i+p u))) = j} :=
  Geometry.measurable_rep H (X := fun σ u => conduct β p h σ (i+p u) (i+p u))
    (fun _ => (Sign.continuous_conduct _ _).measurable) p i j

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost
