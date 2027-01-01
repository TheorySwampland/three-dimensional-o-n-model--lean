module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A near exchange bound in the units of the real numerator, with independent source and coefficient changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile (Primitive Count)
open Equator.Quiet.Profile.Insertion (Frame cut dyadicCost dyadicCost_ge)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Insertion (coefficient)

namespace Near

variable {F : Frame} {w : Window} {B H G K r d l M a q p C L u v : ℝ}
    {g : Primitive.Control} {S : Shell F.ν B g} {f ω : Point 2 → ℝ}
    {W X J : Site → ℝ} {i : Fin 3} {n : ℕ} {c : Point 2}

variable {R : ℝ} {f' ω' : Point 2 → ℝ}

theorem depth_scale (h : Packet F S w M a q p C l) : 128 ≤ w.a*exp F.t := by
  obtain ⟨L,hL,_⟩ := h.common
  have hl : F.ρ ≤ w.u := (hL.ready.radius.trans hL.ready.room).trans
    (h.aperture.trans h.inner)
  have hs := h.outer.trans (mul_le_mul_of_nonneg_right S.fraction.2
    (pos_of_mul_pos_right (hL.ready.smooth.trans_le (hl.trans h.outer)) S.fraction.1.le).le)
  have hh := hL.ready.large.trans (mul_le_mul_of_nonneg_right (hl.trans hs) (exp_pos _).le)
  unfold Shell.δ at hh
  linarith only [hh]

theorem value (h : Packet F S w M a q p C l) (he : F.NearExchange S M a w.v K p)
    (hk : 0 ≤ K) (hd : 0 < d) (ht : S.W*d ≤ 1/8) (hc : d ≤ depth c/100)
    (hR : 1 ≤ R) (hH : |H| ≤ R) (hG : |G| ≤ R)
    (hf : F.PairSource S M p H G f ω) (hf' : F.PairSource S M p H G f' ω')
    (hj : Suitable F 1 c J) (i : Fin 3) :
    |reading F w a f ω (Trim.early F d J) i -
      reading F w a f' ω' (Trim.early F d J) i| ≤ factor S.η * (K*R^2) * d^S.η := by
  have ha := h.slice.size
  have hr := depth_scale h
  have hw := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<128).trans_le hr) (exp_pos _).le
  have hu := zero_lt_one.trans_le (h.test.trans h.edge)
  have hs := inner he hk h.inner h.outer hw hu hr hd ht hc hR hH hG hf hf' hj i

  simp only [ring] at hs
  simp only [reading,← mul_div_assoc,← Finset.sum_div,← sub_div,← Finset.sum_sub_distrib,
    ← mul_sub,Trim.early]
  rw [abs_div,abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by positivity)]
  exact hs.trans_eq (by ring)

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
