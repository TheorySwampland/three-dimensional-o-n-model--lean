module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Zone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weak source parameter and the distant mark pay separate
small powers. Keep the shifted length on the same physical visit
when the endpoint coefficient is evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

def weak (δ ρ : ℝ) := ρ^(-δ)

theorem weak_one (hr : ρ ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) : 1 ≤ weak δ ρ :=
  one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr hd.le)

theorem length (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (he : ∀ y, |ω' y - ω y| ≤ 1) (hk : exp 5 ≤ k) (hc : depth c ≤ k)
    (hy : ‖y‖ ≤ k) : |ω' y| ≤ 4*log k - log ρ := by
  have hh := (s.length_bound d y).2
  rw [Chart.lengths] at hh
  have h₁ : depth (y-c) ≤ 2*k := by
    unfold depth at hc ⊢
    linarith only [hy,hc,norm_sub_le y c]
  have hp := (exp_pos _).trans_le hk
  have ht := log_le_log (depth_pos _) h₁
  rw [log_mul (by norm_num) hp.ne'] at ht
  have h₂ := abs_add_le (ω' y-ω y) (ω y)
  rw [sub_add_cancel] at h₂
  linarith only [h₂,he y,hh,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    (le_log_iff_exp_le hp).mpr hk]

theorem corrected (hd : 0 < δ) (hp : p ∈ Ioc (0:ℝ) (δ/16))
    (hk : exp 5 ≤ k) (hr : ρ ∈ Ioc (0:ℝ) 1)
    (hb : |b| ≤ 4*log k - log ρ) :
    exp (2*p*|b|) ≤ weak δ ρ * k^(δ/2) := by
  have h₀ := (exp_pos _).trans_le hk
  have hl := log_nonpos hr.1.le hr.2
  rw [weak,rpow_def_of_pos hr.1,rpow_def_of_pos h₀,← exp_add,exp_le_exp]
  have he := mul_le_mul_of_nonneg_right hp.2 (abs_nonneg b)
  linarith only [he,mul_le_mul_of_nonneg_left hb hd.le,mul_nonpos_of_nonneg_of_nonpos hd.le hl]

theorem bound (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (he : ∀ y, |ω' y - ω y| ≤ 1) (h : Fee.Stage F S w M a q p D l b U δ)
    (hp : p ≤ δ/16) (ht : 100 ≤ M) (hm : m ≤ M/100) (hL : w.L ≤ exp (M/100))
    (hk : exp 5 ≤ k) (hc : depth c ≤ k) (hw : k ≤ 4*w.L)
    (hD : D ≤ k^(δ/2)) (hy : ‖F.position z‖ ≤ k) :
    |F.correction 1 z ω'| ≤ signal δ (weak δ ρ) k * a := by
  obtain ⟨_,hv,_⟩ := h.common
  have h₀ := (exp_pos _).trans_le hk
  have hb := length s d he hk hc hy
  have hu := log_le_log h₀ (hw.trans (mul_le_mul_of_nonneg_left hL (by norm_num)))
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hu
  have hx : |ω' (F.position z)| ≤ M/2 := by
    linarith only [hb,hu,d.narrow,hm,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h₁ := corrected h.margin.1 ⟨h.exponent,hp⟩ hk d.unit hb
  have ha := h.slice.size
  have he' := mul_le_mul (mul_le_mul_of_nonneg_right hD ha.le) h₁ (exp_pos _).le (by positivity)
  refine (hv.count _ hx).trans (he'.trans_eq ?_)
  unfold signal
  have hh : k^(δ/2)*k^(δ/2) = k^δ := by rw [← rpow_add h₀,add_halves]
  calc
    _ = weak δ ρ * (k^(δ/2)*k^(δ/2)) * a := by ring
    _ = _ := by rw [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
