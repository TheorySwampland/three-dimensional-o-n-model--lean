module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Output
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Scene
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose.Label

/-! A positive marked density gives good frames at both ends of each comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

open Integrate (Mark Pair)

def frame (θ : ℝ) (k : Fin m) (x : World N V E m) :=
  now (Rotation.world G θ x) k.val

variable [Fintype V] [Fintype E]

omit [DecidableEq V] [DecidableEq E] in
theorem measurable_frame (θ : ℝ) (k : Fin m) : Measurable (frame G θ k) :=
  (Convert.continuous_now m k.val).measurable.comp (Excess.continuous_world G θ m).measurable

omit [DecidableEq V] [DecidableEq E] in
theorem frame_eq (θ : ℝ) (k : Fin m) (ν : Measure (World N V E m)) :
    Orbit.scene G θ ν k = ν.map (frame G θ k) := by
  rw [Orbit.scene,Measure.map_map (Convert.continuous_now m k.val).measurable
    (Excess.continuous_world G θ m).measurable]
  rfl

variable {G} {t : E → ℝ} {K : ℝ}

theorem frame_box (w : Difference.Window b (2*C) R) (hs : s ∈ Ito.slab b)
    (hR : 0 < R) (θ : ℝ) (k : Fin m) {z : Mark E} {p : Pair N V E m}
    (hw : 0 < Bands.weight G t Δ C K R z p) :
    let x := frame G θ k (Bands.output G z.2 p)
    ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2 := by
  have hg := Label.good_of_density hR (Choose.density_ne hw)
  have hr := Excess.in_region G θ hg k.isLt.le
  exact w.box G (ω := frame G θ k (Bands.output G z.2 p)) hs hr.1 hr.2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
