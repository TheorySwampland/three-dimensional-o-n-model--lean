module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Spacing
import Mathlib.Tactic.Linarith

/-! At a closed exploration the two sides of the interface are
separated by a band of already matched disclosures. The inner ball
is untouched whenever the long crossing has not occurred. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Finset Function
open Shield.Tree (Balls Reach Through shrink)
open Sweep (State Status exposed start)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {s : State T} {i j : T}

variable {Z : Zone B} {R r l : ℝ} {h m : ℕ} {x y : E}

def Inside (Z : Zone B) (s : State T) (x : E) : Prop :=
  dist Z.z x < Z.outer ∧ ∀ i, mark s i → B.radius i/2 < dist (B.center i) x

theorem Active.agree (ha : Active Z s i) (hc : Closed Z s) : s i = .agree := by
  have hn : ¬ mark s i := by
    intro hm
    have he := ha.avoids i hm
    rw [dist_self] at he
    linarith only [he,B.positive i]
  have ht := hc i ha
  unfold mark exposed at hn
  cases he : s i <;> simp [he] at ht hn ⊢

theorem active_on_cut (hu : Z.use i) (hx : Inside Z s x) (hy : ¬ Inside Z s y)
    (hd : dist (B.center i) x ≤ B.radius i/30)
    (he : dist (B.center i) y ≤ B.radius i/30) : Active Z s i := by
  refine ⟨hu,?_,?_,?_⟩
  · linarith only [hx.1,hd,dist_comm (B.center i) x,dist_triangle Z.z x (B.center i)]
  · intro j hj
    linarith only [hx.2 j hj,hd,dist_triangle (B.center j) (B.center i) x]
  by_contra h₀
  push Not at h₀
  apply hy
  constructor
  · linarith only [h₀.1,he,dist_triangle Z.z (B.center i) y]
  intro j hj
  linarith only [h₀.2 j hj,he,dist_comm (B.center i) y,dist_triangle (B.center j) y (B.center i)]

theorem Legal.inside (hc : Corridor Z m R r l h) (hs : Legal Z R s)
    (hr : 0 < r) (ht : ¬ Through B s m Z.z R r h) (hx : dist Z.z x ≤ l) :
    Inside Z s x := by
  have hp : 0 < (16*(h:ℝ)+4)*r := by positivity
  refine ⟨by linarith only [hp,hc.ample,hx,Tree.shrink_pos hr (m+1)],?_⟩
  intro i hi
  by_contra! he
  obtain ⟨a,ha,h₀⟩ := hs.linked i hi
  have hb (j : T) (hj : mark s j) := hc.small j (hs.used j hj.done)
  apply ht
  refine ⟨mark s,a,i,fun _ h => h,ha,hb,hs.confined _ ha.initial,?_⟩
  linarith only [h₀,hc.ample,hx,he,hb _ hi,hb _ ha.initial,B.positive i,
    dist_triangle Z.z x (B.center i),dist_triangle Z.z (B.center i) (B.center a),
    dist_comm x (B.center i),dist_comm (B.center i) (B.center a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
