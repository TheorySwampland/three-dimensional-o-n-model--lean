module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The marked frames pay both ends of the opened slit. In each
frame the condition is precisely the complementary true circle,
with measurement thickness independent of the chamber radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Metric Set Real Biarc
open Strong.Opening (inset inset_open enlarged exterior Endpoints endpointSum)
open Strong.Hinge (Display Paid arc)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H} {X : H}
    {w l b s : ℝ} {p : ℝ × ℝ} {f : Frame} {z : ℂ} {i j : Bool}

namespace Label

variable (h : Label f p w l b s)
include h

theorem margin : 10^8*b < l/1000 := by linarith only [h.room.thin,h.room.pos]

theorem narrow (hz : z ∈ h.view i) :
    ‖stereo z-mark f p w l s i‖ < 10^8*b := by
  rw [← h.base_at]
  exact hz.1

theorem within (hz : z ∈ h.view i) : z ∈ h.frame i := by
  change ‖stereo z-(h.forward i).base‖ < l/1000
  rw [h.base_at]
  exact (h.narrow hz).trans h.margin

theorem separate (he : i ≠ j) : Disjoint (h.frame j) (h.frame i) := by
  have hi : sign j = -sign i := by
    cases i <;> cases j
    · exact (he rfl).elim
    · norm_num [sign]
    · norm_num [sign]
    exact (he rfl).elim
  refine disjoint_left.mpr fun z hz hy => ?_
  have h₁ := (h.interval hz).2
  rw [hi] at h₁
  linarith only [h₁,(h.interval hy).2,h.level.1]

theorem endpoints (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) :
    Endpoints (planeNet G.net) (shell f p w l) (cut w l b) b s h.frame h.view := by
  refine ⟨⟨fun i => (h.reversed i).disk_open _,fun i => (h.reversed i).disk_rim m hr _,
    fun i => ((h.reversed i).disk_open _).inter (inset_open
      (shell_lip h.room.scale.1 f p l).continuous _),?_,?_,?_⟩,?_⟩
  · exact fun _ _ hz => ⟨h.within hz,(h.enlarged_iff (h.within hz)).mpr hz.2⟩
  · exact fun _ => disjoint_left.mpr fun _ hz hy =>
      hz.2 (subset_closure ((h.enlarged_iff hy).mp hz.1))
  · exact fun _ _ he => disjoint_left.mpr fun _ hz hy =>
      disjoint_left.mp (h.separate he) (h.within hz) hy
  exact fun _ => h.cover

theorem display (i : Bool) :
    Display (h.reversed i) (-active p w s i) (l/2000) (10^10*b) (h.frame i) (h.view i) := by
  have hl := h.room.length.1
  refine ⟨?_,(h.reversed i).disk_open _,?_,
    ((h.reversed i).disk_open _).inter (inset_open
      (shell_lip h.room.scale.1 f p l).continuous _),?_,?_⟩
  · have hh := component (mark f p w l s i-f.base) 0
    rw [h.radius,center,h.base] at hh
    change |mark f p w l s i 0-1| ≤ _ at hh
    change -(3/4:ℝ) ≤ (h.forward i).base 0
    rw [h.base_at]
    linarith only [(abs_le.mp hh).1,h.room.scale.2,hl]
  · exact fun z hz => lt_of_lt_of_le (show ‖stereo z-(h.reversed i).base‖ < l/2000 from hz)
      (by linarith only [hl])
  · intro z hz
    change ‖stereo z-(h.forward i).base‖ < _
    rw [h.base_at]
    linarith only [h.narrow hz,h.room.thin,h.room.pos]
  intro z hz
  change -(10^10*b) ≤ (h.reversed i).score (-active p w s i) (stereo z) ∧ (h.reversed i).score (-active p w s i) (stereo z) ≤ 0
  rw [h.price_score]
  have hi := (h.inside (h.within hz)).mp hz.2
  refine ⟨?_,(neg_nonpos.mpr hi.le)⟩
  have hn : ‖f.pole (active p w s i)‖ ≤ 12 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,f.norm_base,f.norm_normal]
    linarith only [h.bend_bound i]
  have hh := abs_real_inner_le_norm (f.pole (active p w s i)) (stereo z-mark f p w l s i)
  rw [inner_sub_right] at hh
  have ht := score_at (f := f) (p := p) (w := w) (l := l) (s := s) i
  unfold Frame.score at ht ⊢
  linarith only [ht,(abs_le.mp (hh.trans
    (mul_le_mul hn (h.narrow hz).le (norm_nonneg _) (by norm_num)))).1,h.room.pos]

theorem cost {u : Bool → ℝ} (hp : ∀ i, Paid X M (l/2000) (10^10*b)
    (-active p w s i) (u i)) :
    endpointSum X M (shell f p w l) (cut w l b) b s h.frame h.view ≤
      ENNReal.ofReal (u false) + ENNReal.ofReal (u true) := by
  have hi (i : Bool) := (hp i).apply (h.display i) (h.outside i)
  unfold endpointSum
  rw [Fintype.sum_bool,add_comm]
  exact add_le_add (hi false) (hi true)

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
