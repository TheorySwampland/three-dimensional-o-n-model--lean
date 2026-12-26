module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Rotate

/-! The two full-graph polar changes of variables for the path and single-time reference measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open Finset MeasureTheory PhaseDiagram
open Four.Stream (Graph Frame History Profile Center Branch frames radial)
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

theorem film_preserving (G : Graph N V E) (m : ℕ) :
    MeasurePreserving (Function.uncurry (G.film (m := m)))
      ((frames N V E m).prod (XY.product (Frame V E m)))
      ((Stream.reference N V E).prod volume) := by
  have h := parallel (base_preserving G) (sitewise (Branch E) (Polar.points_preserving m))
  have he : Function.uncurry (G.film (m := m)) =
      (fun p : History N V E m × (Phases V E × (Branch E → Fin m → Circle)) =>
        (base G (p.1.1,p.2.1),fun i => Polar.points (p.1.2 i) (p.2.2 i))) ∘
        Prod.map id (filmAngles V E m) := by
    funext p
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i
      rfl
    · funext l
      rfl
    · funext i j
      rfl
  rw [he]
  exact h.comp ((MeasurePreserving.id (frames N V E m)).prod (filmAngles_preserving V E m))

theorem shot_preserving (G : Graph N V E) :
    MeasurePreserving (Function.uncurry G.shot)
      ((radial N V E).prod (XY.product (Stream.Table V E)))
      ((Stream.reference N V E).prod volume) := by
  have h := parallel (base_preserving G) (sitewise (Branch E) Normal.polar_preserving)
  have he : Function.uncurry G.shot =
      (fun p : Profile N V E × (Phases V E × (Branch E → Circle)) =>
        (base G (p.1.1,p.2.1),fun i => Normal.polar (p.1.2 i,p.2.2 i))) ∘
        Prod.map id (shotAngles V E) := by
    funext p
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i
      rfl
    · funext l
      rfl
    · funext i
      rfl
  rw [he]
  exact h.comp ((MeasurePreserving.id (radial N V E)).prod (shotAngles_preserving V E))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
