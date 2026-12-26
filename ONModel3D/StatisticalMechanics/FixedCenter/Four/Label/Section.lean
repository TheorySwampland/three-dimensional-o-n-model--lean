module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Control
import Mathlib.Tactic

/-! Reduce a path-space test to the Gaussian estimate for one real column.
One output in the support suffices to bound all active splices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}
variable [DecidableEq E] {i : Index E} {rev : Bool} {j : Fin m}
  {M : World N V E m → ℝ} {H : Snapshot N V E → ℝ}

variable [Fintype E] {L : ℝ} {f : Clip.Column m → ℝ} {u : Clip.Column m}

theorem Test.slice (a : Test rev j i C R A M H)
    (hz : Good C R (setColumn ω i u)) (hc : Control rev j R L f) :
    Clip.Slice rev j R L A f (fun w => M (setColumn ω i w))
      (fun x => H (setValue ω i (Innovation.node rev j) x)) := by
  refine ⟨hc.meas,a.measM.comp (measurable_setColumn ω i),a.measH.comp
    (measurable_setValue ω i _),fun w _ => hc.pos w,hc.compare,?_,?_,hc.shift⟩
  · intro w hw
    rw [← now_setColumn]
    exact a.score _ (good_setColumn hz hw.le)
  intro w hw w' hw'
  refine a.range _ (good_setColumn hz hw.le) _ (good_setColumn hz hw'.le) rfl ?_
  intro l hl
  rw [column_other _ _ hl,column_other _ _ hl]

theorem Test.local_of (a : Test rev j i C R A M H)
    {S : Mesh.Sample m (Index E) → World N V E m}
    {D : Mesh.Sample m (Index E) → ℝ} {W : Mesh.Sample m (Index E)}
    (hz : Good C R (setColumn ω i u)) (hc : Control rev j R L f)
    (hs : ∀ w, S (Clip.splice W i w) = setColumn ω i w)
    (hd : ∀ w, D (Clip.splice W i w) = Clip.χ R w () * f w) :
    Clip.Local rev j i R L A D (fun V => M (S V))
      (fun V => H (now (S V) (Innovation.node rev j))) W := by
  refine ⟨_,_,_,a.slice hz hc,fun w => ⟨hd w,fun _ => ?_⟩⟩
  dsimp only
  rw [hs,now_setColumn]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
