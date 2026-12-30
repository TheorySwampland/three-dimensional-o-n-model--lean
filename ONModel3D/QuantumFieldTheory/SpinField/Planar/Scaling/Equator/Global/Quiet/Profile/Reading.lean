module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Bound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The magnetic part of the curvature profile at logarithmic length t.
It is the pole reading per volume of the cap, times the codimension of
the field read from the smooth unit. On a clear and steady range of
lengths it is controlled in the sense of the potential correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open Sphere
open Peak.Curvature (Controlled)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {s t : ℝ}

/-- The codimension three minus the logarithmic slope of the inverse unit. -/
def codim (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : ℝ :=
  3 + smooth ν (deriv bump) t/2

/-- The magnetic profile for a source cut off at radius R s. -/
def magnetic (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (t : ℝ) (R : ℝ → ℝ)
    (hR : ∀ s, 0 < R s) (s : ℝ) : ℝ := codim ν t*(pole hν S t R hR s/capVolume s)

theorem codim_mem (h : Steady ν t) : codim ν t ∈ Icc (1:ℝ) 3 := by
  unfold codim
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem magnetic_controlled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {K : ℝ}, 0 < K → ∃ (C x₀ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 ≤ x₀ ∧
      ∀ {t x : ℝ} {R : ℝ → ℝ} (hR : ∀ s, 0 < R s), N₀ ≤ width t → x₀ ≤ x → x ≤ t →
        Ready ν ε K t (exp x) → (∀ s ∈ Ioc (0:ℝ) 1, exp x ≤ R s) →
        Measurable (magnetic hν S t R hR) → Controlled C x (magnetic hν S t R hR) := by
  obtain ⟨ε,hε,h⟩ := pole_affine hν hS
  obtain ⟨U,hU,N₁,hup⟩ := pole_le hν hS
  refine ⟨ε,hε,fun {K} hK => ?_⟩
  obtain ⟨C,n₀,N₀,hC,haff⟩ := h hK
  refine ⟨3*C+3*U,max 1 (56*(n₀+1)),max N₀ N₁,by positivity,by positivity,?_⟩
  intro t x R hR hN hx hxt hready hfar hm
  obtain ⟨hN₀,hN₁⟩ := max_le_iff.mp hN
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  have hd := codim_mem (by simpa using hready.2 0 ⟨le_rfl,log_nonneg one_le_two⟩)
  have hd₀ : 0 ≤ codim ν t := zero_le_one.trans hd.1
  let n := ⌈x/55⌉₊
  have hnx : x ≤ 55*n := by linarith only [Nat.le_ceil (x/55)]
  have hnu : (n:ℝ) ≤ x/55+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hn₀ : n₀ ≤ n := by
    have : (n₀:ℝ) ≤ n := by linarith only [hnx,hx₂,Nat.cast_nonneg (α := ℝ) n₀]
    exact_mod_cast this
  have hl₁ := log_two_gt_d9
  have hl₂ := log_two_lt_d9
  have hpow : (2:ℝ)^n = exp (n*log 2) := by rw [exp_natCast_mul,exp_log two_pos]
  have hup₂ : (2:ℝ)^n ≤ exp x := by
    rw [hpow,exp_le_exp]
    nlinarith only [hnu,hl₂,hx₁,Nat.cast_nonneg (α := ℝ) n]
  have hlow : (1/2:ℝ)^(80*n+160) ≤ exp (-x) := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ 160)).trans ?_
    rw [one_div,inv_pow,show (2:ℝ)^(80*n) = exp (((80*n : ℕ):ℝ)*log 2) by
      rw [exp_natCast_mul,exp_log two_pos],← exp_neg,exp_le_exp]
    push_cast
    nlinarith only [hnx,hl₁,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨a,b,ha,hb,hab⟩ := haff hR hN₀ hready hn₀ hup₂ fun s hs => hup₂.trans (hfar s hs)
  have hmul {c : ℝ} (hc : |c| ≤ C) : |codim ν t*c| ≤ 3*C := by
    rw [abs_mul,abs_of_nonneg hd₀]
    exact mul_le_mul hd.2 hc (abs_nonneg _) (by norm_num)
  refine ⟨codim ν t*a,codim ν t*b,hm,?_,(hmul ha).trans (by linarith only [hU]),
    (hmul hb).trans (by linarith only [hU]),fun s hs => ?_,fun s hs => ?_⟩
  · have := add_one_le_exp x
    linarith only [this,hx₁]
  · have hp : 0 < s := (exp_pos _).trans_le hs.1
    have hs₂ : s^2 ≤ s^(7/4:ℝ) := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_ge hp hs.2 (by norm_num)
    calc
      _ = codim ν t*|pole hν S t R hR s/capVolume s - (a+b*s)| := by
        rw [magnetic,show codim ν t*(pole hν S t R hR s/capVolume s) -
          (codim ν t*a+codim ν t*b*s) = codim ν t*(pole hν S t R hR s/capVolume s-(a+b*s)) by ring,
          abs_mul,abs_of_nonneg hd₀]
      _ ≤ 3*(C*s^2) := mul_le_mul hd.2 (hab s (hlow.trans hs.1) hs.2) (abs_nonneg _) (by norm_num)
      _ ≤ (3*C+3*U)*s^(7/4:ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left hs₂ hC.le,mul_nonneg hU.le (rpow_nonneg hp.le (7/4))]
  · have hp : 0 < s := zero_lt_one.trans_le hs.1
    have hw : (1:ℝ) ≤ width t := by exact_mod_cast width_pos t
    have hsd : side s ≤ 2*width t := by
      rw [side,max_eq_right hs.1]
      refine mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩) two_pos.le
      calc
        s ≤ exp t := hs.2.trans (exp_le_exp.mpr hxt)
        _ ≤ width t := Nat.le_ceil _
        _ ≤ _ := by nlinarith only [hw]
    obtain ⟨h₀,h₁⟩ := hup hR hN₁ hp hsd
    have hv := capVolume_pos hp.le
    have hq : pole hν S t R hR s/capVolume s ≤ U := (div_le_iff₀ hv).mpr h₁
    have hq₀ : 0 ≤ pole hν S t R hR s/capVolume s := div_nonneg h₀ hv.le
    rw [magnetic,abs_of_nonneg (mul_nonneg hd₀ hq₀)]
    calc
      _ ≤ 3*U := mul_le_mul hd.2 hq hq₀ (by norm_num)
      _ ≤ (3*C+3*U)*s := by nlinarith only [hs.1,hC,hU]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
