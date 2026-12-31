module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Write

/-! At an active task it suffices to compare the posteriors with
the local experiment after including its raw boundary. The tower
then removes that boundary before deciding which disclosure to use. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

open Function
open Sweep (State Status start exposed)
variable {T : Type} [Fintype T] {i j : T} {s : State T} {v : Status}
    {x y x' y' : (Pattern 2 Λ × W)} {D F : Evidence W}

open Frontier (Bounded Reads Compare)
variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {P : Panel T W} {a b : (Pattern 2 Λ × W)} {θ : ℝ} {w : Weight Λ W}
    {V : T → Probe Λ W}

def hits (V : T → Probe Λ W) (θ : ℝ) (i : T) := (V i).hit θ

omit [Fintype T] in
theorem exposes (ha : ∀ i, (V i).wall.Adds (P.all i)) (θ : ℝ) :
    Exposes P (hits V θ) where
  binary i := (V i).binary θ
  fixed i _ _ h := (V i).hit_eq θ ((ha i).same h)

structure Local (v : Probe Λ W) (w : Weight Λ W) (D : Evidence W) (x : (Pattern 2 Λ × W)) : Prop where
  known : ∀ z, D.same x z → v.known.same x z
  equal : ∀ z, D.same x z → ∀ f, Bounded f → Reads v.read.view f →
    (∫ y, f y ∂w.posterior (D.join v.wall) z) = ∫ y, f y ∂v.ref.posterior v.wall z

namespace Local

variable {v : Probe Λ W}

theorem predicts (hl : Local v w D x) (hθ : 0 ≤ θ) (hj : Bounded (v.hit θ)) :
    March.Predicts (w.posterior D x) (v.ref.posterior v.known x) v.read.view (v.hit θ) θ := by
  refine March.predicts (P := v.ref.posterior v.wall) hθ hj ?_ ?_
  · intro f hf hr
    refine Eq.trans (integral_congr_ae ?_)
      (hf.invariant (w.posterior (D.join v.wall)) (w.keep (D.left _) x))
    filter_upwards [w.stay D x] with z hz
    exact (hl.equal z hz f hf hr).symm
  filter_upwards [w.stay D x] with z hz
  rw [v.ref.same _ (hl.known z hz)]
  exact v.detected θ z

end Local

structure Ready (P : Panel T W) (D F : Evidence W) (s : State T) (x y : (Pattern 2 Λ × W)) (i : T)
    (V : T → Probe Λ W) (w : Weight Λ W) where
  common : (V i).known.same x y
  left : Local (V i) w (P.stage D s) x
  right : Local (V i) w (P.stage F s) y
  put : Write P D s x i (V i).read
  get : Write P F s y i (V i).read
  matched : ∀ z, (P.one i).same (put.put z) (get.put z)

theorem Ready.inspect (r : Ready P D F s x y i V w)
    (hθ : 0 ≤ θ) (hj : Bounded ((V i).hit θ)) (he : Exposes P (hits V θ))
    (h : Pair P (hits V θ) D F a b s x y) (hi : s i = .fresh) :
    March.Inspect (live P (hits V θ) w D F a b) s i
      (w.posterior (P.stage D s) x) (w.posterior (P.stage F s) y) (hits V θ) θ := by
  have hr := r.right.predicts hθ hj
  rw [← (V i).ref.same _ r.common] at hr
  exact ⟨⟨_,(V i).read.view,(V i).ref.posterior (V i).known x,inferInstance,
    r.left.predicts hθ hj,hr,_,_,inferInstance,inferInstance,
    single h he w hi r.put r.get r.matched⟩,bulk h he w hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
