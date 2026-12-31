module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The annulus agrees with the two supporting circles at its
middle. Its positive levels, including their changes of active
support, are contained in a fixed finite collection of seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Metric Real Set Biarc
open Strong.Opening (inset lip_shift lip_abs)
open Strong.Taper (lip_opposite)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace

def cap (f : Frame) (p : ℝ × ℝ) (w : ℝ) (z : ℂ) :=
  max (min (depth w p.1 z) (depth w p.2 z)) (max
    (min (-coord f (stereo z)) (depth w p.1 z)) (min (coord f (stereo z)) (depth w p.2 z)))

def shell (f : Frame) (p : ℝ × ℝ) (w l : ℝ) (z : ℂ) :=
  min (l/6-|offset w l z|) (cap f p w z)

variable {w l b s : ℝ} {z : ℂ} {f : Frame} {p : ℝ × ℝ}

theorem shell_lip (hw : 0 < w) (f : Frame) (p : ℝ × ℝ) (l : ℝ) :
    LipschitzWith 1 (shell f p w l) := by
  have hh : LipschitzWith 1 (fun z => -coord f (stereo z)) := by
    simpa only [zero_sub] using lip_opposite (coord_lip f) 0
  have h₁ := depth_lip hw p.1
  have h₂ := depth_lip hw p.2
  unfold shell cap offset
  simpa only [max_self] using
    (lip_opposite (lip_abs (lip_shift radius_lip (center w l))) (l/6)).min
      ((h₁.min h₂).max ((hh.min h₁).max ((coord_lip f).min h₂)))

theorem Room.interval (h : Room w l b) (hz : |offset w l z| ≤ l/6) :
    w/2 ≤ radius z ∧ radius z < w := by
  unfold offset center at hz
  exact ⟨by linarith only [(abs_le.mp hz).1,h.length.2,h.scale.1],
    by linarith only [(abs_le.mp hz).2,h.length.1]⟩

theorem Room.near (h : Room w l b) (hz : 0 ≤ shell f p w l z) :
    w/4 ≤ radius z ∧ radius z < w := by
  have hh := h.interval (sub_nonneg.mp (le_min_iff.mp hz).1)
  exact ⟨(by linarith only [hh.1,h.scale.1]),hh.2⟩

theorem Room.inside (h : Room w l b) (hf : f.base = north)
    (hg : f.normal = triple 0 1 0) (p : ℝ × ℝ) :
    inset (shell f p w l) 0 = {z | |offset w l z| < l/6} ∩ f.cut p 0 := by
  ext z
  change 0 < min _ (cap f p w z) ↔ |offset w l z| < l/6 ∧ _
  rw [lt_min_iff,sub_pos]
  refine and_congr_right fun hz => ?_
  have ht : w/4 ≤ radius z := by linarith only [(h.interval hz.le).1,h.scale.1]
  simp only [cap,lt_max_iff,lt_min_iff,neg_pos,depth_iff hf hg h.scale.1 ht,
    shift,mul_zero,zero_div,sub_zero,Frame.cut,mem_preimage,Frame.panel,mem_ofPred_eq,coord]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

theorem Room.cut_edge (h : Room w l b) (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (s : ℝ) :
    Seam 𝓜 {z | cut w l b z = s} := by
  refine ((radius_rim m hr (center w l+s)).union
    ((linear_rim m hr (-(60*b)) s h.ratio.1 w l).union
      (linear_rim m hr (60*b) s h.ratio.1 w l))).mono m ?_
      (isClosed_eq h.lip.continuous continuous_const)
  intro z hz
  change cut w l b z = s at hz
  unfold cut at hz
  by_cases hi : max (offset w l z) (slow l b*offset w l z-60*b) ≤ slow l b*offset w l z+60*b
  · rw [min_eq_left hi] at hz
    by_cases hk : slow l b*offset w l z-60*b ≤ offset w l z
    · rw [max_eq_left hk,offset] at hz
      exact .inl (show radius z = center w l+s by linarith only [hz])
    rw [max_eq_right (le_of_not_ge hk)] at hz
    exact .inr (.inl hz)
  rw [min_eq_right (le_of_not_ge hi)] at hz
  exact .inr (.inr hz)

theorem Room.cut_rim (h : Room w l b) (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hs : 0 < s) : Seam 𝓜 {z | |cut w l b z| = s} := by
  refine ((h.cut_edge m hr s).union (h.cut_edge m hr (-s))).mono m ?_
    (isClosed_eq h.lip.continuous.abs continuous_const)
  exact fun _ hz => (abs_eq hs.le).mp hz

theorem Room.shell_rim (h : Room w l b) (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (p : ℝ × ℝ) (hs : 0 ≤ s) : Seam 𝓜 {z | shell f p w l z = s} := by
  have hh (a : ℝ) : Seam 𝓜 {z | f.score a (stereo z) = 0} := by
    have hn : f.pole a ≠ 0 := by
      intro he
      have hi := f.pole_dot a a
      rw [he,inner_zero_left] at hi
      linarith only [hi,mul_self_nonneg a]
    exact (spherical m hr hn a).mono m (fun _ hz => (sub_eq_zero.mp hz).symm)
      (isClosed_eq (Strong.Hinge.continuous_score f a) continuous_const)
  have hn := norm_ne_zero_iff.mp (f.norm_tangent.trans_ne one_ne_zero)
  refine (((radius_rim m hr (center w l + (l/6-s))).union
    (radius_rim m hr (center w l - (l/6-s)))).union
      (((spherical m hr hn s).union (spherical m hr hn (-s))).union
        ((hh (p.1-shift w s)).union (hh (p.2-shift w s))))).mono m ?_
    (isClosed_eq (shell_lip h.scale.1 f p l).continuous continuous_const)
  intro z hz
  have he : shell f p w l z = s := hz
  have hu := (h.near (hs.trans_eq he.symm)).1
  have hd (a : ℝ) (ht : depth w a z = s) : f.score (a-shift w s) (stereo z) = 0 := by
    rw [exact_score hf hg h.scale.1 hu,ht,sub_self,mul_zero]
  rw [shell,cap] at he
  by_cases hi : l/6 - |offset w l z| = s
  · left
    unfold offset at hi
    rcases le_total 0 (radius z-center w l) with hv|hv
    · rw [abs_of_nonneg hv] at hi
      exact .inl (show radius z = _ by linarith only [hi])
    rw [abs_of_nonpos hv] at hi
    exact .inr (show radius z = _ by linarith only [hi])
  right
  have h₁ : ∀ {a b : ℝ}, min a b = s → a = s ∨ b = s :=
    fun {a b} he => (min_choice a b).imp (fun ha => ha.symm.trans he) (fun hb => hb.symm.trans he)
  have h₂ : ∀ {a b : ℝ}, max a b = s → a = s ∨ b = s :=
    fun {a b} he => (max_choice a b).imp (fun ha => ha.symm.trans he) (fun hb => hb.symm.trans he)
  rcases h₂ ((h₁ he).resolve_left hi) with hl|hr'
  · exact .inr ((h₁ hl).imp (hd _) (hd _))
  rcases h₂ hr' with hu|hu
  · rcases h₁ hu with hc|hc
    · exact .inl (.inr (neg_eq_iff_eq_neg.mp hc))
    exact .inr (.inl (hd _ hc))
  rcases h₁ hu with hc|hc
  · exact .inl (.inl hc)
  exact .inr (.inr (hd _ hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
