module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a common measurable bound before choosing the two
frames of a reading. The bound allows either hand for each
frame and any background satisfying the local bracket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Real Set Biarc Bridge
open Loop (patch)
open Tip (Allow Total bend)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T R d C A w e c l t : ℝ}

local notation "𝓜" => planeNet G.net

def amount (A C l t d : ℝ) := 4*feeCost A t l + 28*d*C

variable [TopologicalSpace.SeparableSpace H]

theorem fees (m : Seamless 𝓜) (hC : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T)) (he : e^2 = 1)
    (hc : |c| = 6) (hl : Duration l) (hw : w ∈ Biarc.small) (hp : 0 < w)
    (ht : t ∈ Ioc 0 (l/2)) (ha : 0 ≤ A) (h : Total (ξ T) 𝓜 l w A) :
    ∃ B, Allow B (feeCost A t l+feeCost A t l) ∧ ∀ z : ℝ × ℝ, ∀ g : Frame,
      -(3/4:ℝ) ≤ g.base 0 →
      g.fee (ξ T) 𝓜 (pair e c z) w (Frame.width w t) ≤ B z := by
  have hi := shift_allow m hC hΩ hr v he hc hl hw hp ht ha h
  refine ⟨_,(hi (-1) (by norm_num)).add (hi 1 (by norm_num)),fun z g hg => ?_⟩
  obtain ⟨u⟩ := Frame.move hr hg
    (show -(3/4:ℝ) ≤ (Frame.origin g.hand g.hh).base 0 by change -(3/4:ℝ) ≤ 1; norm_num) rfl
  rw [u.fee v.unit (u.source T) (by linarith only [hw.2] : 2*w ≤ 1/100)]
  have hj (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) (hh : a = b) :
      Frame.origin a ha = Frame.origin b hb := Frame.ext rfl rfl hh
  rcases sq_eq_one_iff.mp g.hh with h'|h'
  · rw [hj _ 1 g.hh (by norm_num) h']
    exact le_add_of_nonneg_left bot_le
  rw [hj _ (-1) g.hh (by norm_num) h']
  exact le_add_of_nonneg_right bot_le

theorem bill (m : Seamless 𝓜) (hC : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T)) (he : e^2 = 1)
    (hl : Duration l) (hw : w ∈ Biarc.small) (hp : 0 < w)
    (ht : t ∈ Ioc 0 (l/2)) (ha : 0 ≤ A) (h : Total (ξ T) 𝓜 l w A)
    (hR : R ≤ 1/100) (hd : d ∈ Ioc (0:ℝ) (1/8)) (hc : 0 ≤ C)
    (hi : Bridge.Interior (ξ T) 𝓜 R C) :
    ∃ B, Allow B (amount A C l t d) ∧ Pays (ξ T) 𝓜 R w t d e B := by
  obtain ⟨F,hF,h₁⟩ := fees m hC hΩ hr v he (by norm_num : |(-6:ℝ)| = 6) hl hw hp ht ha h
  obtain ⟨H',hH,h₂⟩ := fees m hC hΩ hr v he (by norm_num : |(6:ℝ)| = 6) hl hw hp ht ha h
  obtain ⟨j,a,b,hj,ha',hu,hj'⟩ := reading_allow m hr v hR hd hc hi (-1) (by norm_num)
  obtain ⟨k,a',b',hk,hb',hv,hk'⟩ := reading_allow m hr v hR hd hc hi 1 (by norm_num)
  refine ⟨_,((hF.add (hj'.add hk')).add hH).relax (by unfold amount; linarith only),?_⟩
  intro z hz P Q Y f g hP hQ hY h₃ h₄ h₅ hg
  have hs := (Tip.right_bend hz.2).1
  have hh (w : Frame) (r : ℝ) := hg.bound (j := w) (a := r) m hr v hC hΩ hP hQ hY h₃ h₄ h₅
  rcases sq_eq_one_iff.mp f.hh with h'|h'
  · exact (hh k _ (by linarith only [hv,hs] : a' ≤ bend z.2) hd.1.le b' hb' (hk.trans h'.symm)).trans
      (add_le_add (add_le_add (h₁ z g hg.visible) (le_add_of_nonneg_left bot_le)) (h₂ z g hg.visible))
  exact (hh j _ (by linarith only [hu,hs] : a ≤ bend z.2) hd.1.le b ha' (hj.trans h'.symm)).trans
    (add_le_add (add_le_add (h₁ z g hg.visible) (le_add_of_nonneg_right bot_le)) (h₂ z g hg.visible))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end
