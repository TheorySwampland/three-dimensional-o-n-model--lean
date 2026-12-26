module

public import ONModel3D.StatisticalMechanics.Cylinder.Facing.Definition

/-! Fixing the first layer direction preserves all observables invariant under common rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Facing

open MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {β : ℝ} {m : ℕ}

/-- The orbit map for both layers under the frame chosen from the first. -/
def pair (p : Draw N L × Layer N L) :=
  (face p.1, turn L (rotation p.1) p.2)

theorem pair_preserving (N L : ℕ+) (β : ℝ) :
    MeasurePreserving pair ((draw N L β).prod (Stationary.law N L β)) (reference N L β) := by
  have hm : Measurable (Function.uncurry fun p : Draw N L =>
      (turn L (rotation p) : Layer N L → Layer N L)) :=
    measurable_turn_pair N L _ _ ((measurable_rotation N L).comp measurable_fst) measurable_snd
  exact (face_preserving N L β).skew_product hm (ae_of_all _ fun p =>
    (Stationary.turn_preserving L β (rotation p)).map_eq)

theorem forget (N L : ℕ+) (β : ℝ) :
    MeasurePreserving (fun p : Draw N L × Layer N L => (p.1.1,p.2))
      ((draw N L β).prod (Stationary.law N L β)) (independent N L β) :=
  measurePreserving_fst.prod (MeasurePreserving.id _)

theorem ae_normal (N L : ℕ+) (β : ℝ) :
    ∀ᵐ s ∂law N L β, normal s = north N := by
  refine ae_map_iff (measurable_face N L).aemeasurable
    (measurableSet_eq_fun measurable_normal measurable_const) |>.mpr ?_
  exact ae_of_all _ face_normal

theorem average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) {F : Layer N L × Layer N L → E} (hm : StronglyMeasurable F)
    (hi : ∀ (g : GroupO N) s t, F (turn L g s, turn L g t) = F (s,t)) :
    (∫ z, F z ∂reference N L β) = ∫ z, F z ∂independent N L β := by
  let μ := (draw N L β).prod (Stationary.law N L β)
  have h (X : Draw N L × Layer N L → Layer N L × Layer N L) {ν : Measure _}
      (hp : MeasurePreserving X μ ν) :
      (∫ z, F z ∂ν) = ∫ p, F (X p) ∂μ := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  rw [h _ (pair_preserving N L β),h _ (forget N L β)]
  exact integral_congr_ae (ae_of_all _ fun p => hi (rotation p.1) p.1.1 p.2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Facing
end
