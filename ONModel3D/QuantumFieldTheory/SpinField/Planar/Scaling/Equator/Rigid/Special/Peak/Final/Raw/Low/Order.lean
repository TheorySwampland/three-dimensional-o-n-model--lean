module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Access
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the screening order after fixing the spatial and
curvature exponents. No visit-dependent constant enters this choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}
variable {M B T : ℝ} {d' : Data}

structure Plan (Y Z C k : ℝ) (m : ℕ) : Prop where
  left : 1 ≤ Y
  local_power : 1 ≤ Z
  power : 1 ≤ C
  order : 16 ≤ k
  room : 16*(Z+16) ≤ k
  inside : (k+1)*Y+k ≤ (m:ℝ)
  outside : (k+1)*Low.order C+k ≤ (m:ℝ)

theorem plan (hy : 1 ≤ Y) (hz : 1 ≤ Z) (hc : 1 ≤ C) :
    ∃ k m, Plan Y Z C k m := by
  let k := 16*(Z+16)
  obtain ⟨m,hm⟩ := exists_nat_ge (max ((k+1)*Y+k) ((k+1)*order C+k))
  exact ⟨k,m,hy,hz,hc,by unfold k; linarith only [hz],le_rfl,
    (le_max_left ..).trans hm,(le_max_right ..).trans hm⟩

def Compare (Y Z C k J B K V : ℝ) (m : ℕ) :=
  ∀ {d : Data} {τ ε a M D ℓ : ℝ}, Index d.s ℓ k → D ≤ ℓ →
    Access d C K ε a M m → Access (vary d τ) C K ε a M m →
    Account d.F d.w D J B a M Y Z m → 0 < ε → d.s/2 ≤ τ → τ ≤ d.s →
    ∀ R > (0:ℝ), |d.band R/d.s - (vary d τ).band R/τ| ≤
      V*a^2*d.s^(3/4:ℝ)*tail R

theorem compare (p : Plan Y Z C k m) (hj : 1 ≤ J) (hb : 1 ≤ B) (hk : 1 ≤ K) :
    ∃ V > (0:ℝ), Compare Y Z C k J B K V m := by
  obtain ⟨U,hU,hu⟩ := interior
  obtain ⟨T,hT,ht⟩ := outer p.power hk m
  let V := max (U*((3*J+2*B)*10^6)) (2*T)
  refine ⟨V,lt_of_lt_of_le (mul_pos two_pos hT) (le_max_right ..),?_⟩
  intro d τ ε a M D ℓ h hd e f g hp hl hh R hr
  have hs := h.curve
  have hi := tail_pos hr
  have hc := half_le_self hs.le
  rcases le_total R (ℓ/10^7) with he|he
  · have h₁ := e.covered h hc le_rfl g hd hj hb hr he
    have h₂ := f.covered h hl hh g hd hj hb hr he
    have h₃ := mul_le_mul_of_nonneg_left (h.spend hl hh p.left p.local_power hj hb
      p.inside p.room hr (by linarith only [h.large,he]) a) hU.le
    refine (hu h₁ h₂ hl hh).trans ?_
    refine le_trans (le_of_eq ?_) (h₃.trans ?_)
    · simp only [vary,mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg a)) (by positivity)) hi.le)
    ring
  have h₁ := ht h p.outside (e.remote h hc le_rfl p.power hk hp he) hc le_rfl
  have h₂ := ht h p.outside (f.remote h hl hh p.power hk hp he) hl hh
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg a)) (by positivity)) hi.le)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
