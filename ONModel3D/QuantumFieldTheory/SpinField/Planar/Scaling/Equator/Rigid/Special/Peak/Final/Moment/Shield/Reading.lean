module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the two separate pairings or one estimate on the joint reading. The point insertion matters only within the sensor neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}
variable {F : Frame} {f g : Point 2 → ℝ}
variable {z : Site} {x : Point 2} {ω : Point 2 → ℝ} {u w b l U K : ℝ} {n : ℕ}
variable {A r W : ℝ} {p : Point 2}

variable {m : ℕ} {C : ℝ}

theorem pair_eq (ha : 0 < a) :
    F.pair u v z f ω = cov F f (leg F a u 0 f ω) (leg F a v z f ω) * a^2 := by
  rw [← Source.Cloud.pair_leg,div_mul_cancel₀ _ (pow_pos ha _).ne']

theorem from_split (h : Ends F z x f g ω u v a l U) (hs : Split F z f g l ε)
    (ha : 0 < a) (he : 0 ≤ ε) (hc : 2*ε ≤ C/W^m) : Bounds F z x f g ω u v a U W C m := by
  have h₁ := hs.1.cov h.left h.right
  have h₂ := hs.2.cov h.left' h.right'
  have h₃ := hs.1.cov h.left h.point
  constructor
  · rw [pair_eq ha,pair_eq ha,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg a)]
    refine mul_le_mul_of_nonneg_right ((abs_sub ..).trans ((add_le_add h₂ h₁).trans ?_))
      (sq_nonneg a)
    exact (show ε*U*U + ε*U*U = 2*ε*U^2 by ring).le.trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg U))
  intro _
  exact h₃.trans ((show ε*U*U = ε*U^2 by ring).le.trans
    (mul_le_mul_of_nonneg_right ((show ε ≤ 2*ε by linarith).trans hc) (sq_nonneg U)))

theorem from_joint (h : Field F f g x) (hl : Small F l) (hp : Shield.Packing K n)
    (hn : n ≤ ⌈8*l*exp F.t⌉₊) (hz : 10^7*l ≤ ‖F.position z‖)
    (hu : Ends F z x f g ω u v a l U) (hs : Joint F z x f g l ε)
    (ha : 0 < a) (hc : (K+2)*ε ≤ C/W^m) : Bounds F z x f g ω u v a U W C m := by
  obtain ⟨hx,hz',t,R,d,hs,hi⟩ := hs
  refine ⟨?_,fun h' => False.elim (not_lt_of_ge h' hz')⟩
  have hu' := hu.left'
  rw [hu.fixed hx] at hu'
  have hh := product_change hs h.free h.smooth h.first h.second h.nonneg h.inc hi hp hn
    hl.positive hl.many hz hu.left hu.right hu'
  rw [pair_eq ha,pair_eq ha,hu.fixed hx,hu.fixed' hz'.le,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg a)]
  refine mul_le_mul_of_nonneg_right (hh.trans ?_) (sq_nonneg a)
  rw [← mul_assoc,mul_comm ε]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg U)

theorem large (h : Field F f g x) (hl : Small F l) (hp : Shield.Packing K n)
    (hn : n ≤ ⌈8*l*exp F.t⌉₊) (hz : 10^7*l ≤ ‖F.position z‖)
    (hu : Ends F z x f g ω u v a l U) (ha : 0 < a) (he : 0 ≤ ε)
    (hc : (K+2)*ε ≤ C/W^m) (hr : 1 ≤ r) (hx : 10000*r^2 ≤ 1 + ‖x‖)
    (hs : p = 0 ∨ p = x) (h₁ : Wall F f g p 16 r ε) (h₂ : Wall F f g p (128*r) r ε) :
    Bounds F z x f g ω u v a U W C m := by
  rcases dichotomy (z := z) h hl hr hx hs h₁ h₂ with hh|hh
  · exact from_split hu hh ha he ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hp.pos.le) he).trans hc)
  exact from_joint h hl hp hn hz hu hh ha hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
