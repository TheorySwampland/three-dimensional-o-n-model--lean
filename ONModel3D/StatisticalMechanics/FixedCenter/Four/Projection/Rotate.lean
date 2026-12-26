module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Reindex

/-! Conditional on all central phases, relative leaf angles still have product Haar law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open Finset MeasureTheory PhaseDiagram
open Four.Stream (Graph Frame History Profile Center Branch frames radial)
open LeeYang (prior)
open scoped ENNReal

variable {V E : Type}

/-- Use the central angle as the reference direction at each adjacent leaf. -/
def relative (p : Phases V E) (θ : Branch E → Circle) (i : Branch E) :=
  θ i / p.2 (i.1.1,i.2)

theorem continuous_relative :
    Continuous (Function.uncurry (relative (V := V) (E := E))) :=
  continuous_pi fun i =>
    ((continuous_apply i).comp continuous_snd).div'
      ((continuous_apply (i.1.1,i.2)).comp continuous_fst.snd)

theorem relative_preserving [Fintype E] (p : Phases V E) :
    MeasurePreserving (relative p) (XY.product (Branch E)) (XY.product (Branch E)) :=
  measurePreserving_pi (fun _ : Branch E => XY.uniform) (fun _ => XY.uniform)
    (fun i => measurePreserving_div_right XY.uniform (p.2 (i.1.1,i.2)))

def shotAngles (V E : Type) (θ : Stream.Table V E → Circle) :
    Phases V E × (Branch E → Circle) :=
  (((fun i => θ (true,.inl i),fun i => θ (false,.inl i)),
    fun l => θ (l.2,.inr (.inl l.1))),
    fun i => θ (i.2,.inr (.inr i.1)) / θ (i.2,.inr (.inl i.1.1)))

theorem shotAngles_preserving (V E : Type) [Fintype V] [Fintype E] :
    MeasurePreserving (shotAngles V E) (XY.product (Stream.Table V E))
      ((phases V E).prod (XY.product (Branch E))) := by
  have h := separate_preserving (tableIndex V E)
  have hs := (MeasurePreserving.id (phases V E)).skew_product
    continuous_relative.measurable (ae_of_all _ fun p => (relative_preserving p).map_eq)
  exact hs.comp h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
