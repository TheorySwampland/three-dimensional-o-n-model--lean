module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Sector.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose rational chord widths comparable to the square root of the product of aperture and distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector

open Real Set Filter MeasureTheory
open Latitude (widths belt)
open Refined.Stack (Bound)
open scoped ENNReal Topology

variable {u a U s t β K D B σ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ≥0∞}

/-- The geometric hypotheses at one scale. The parameter K absorbs
the required slack in the aperture of the pencil. -/
structure Scale (K β U u a : ℝ) : Prop where
  range : u ∈ Icc U (π/2)
  width : a ∈ Ioc (0:ℝ) (1/K)
  tiny : K*a ≤ u
  thin : K*β*u ≤ a^2
  usable : a^2 ≤ 10^40*K*β*u

def Cuts (K D σ β U : ℝ) (f : ℝ → ℝ → ℝ → ℝ≥0∞) :=
  ∀ (u : ℝ) (q : ℚ), Scale K β U u q → ∀ s t : ℝ, Cell U u s t q →
    Bound (D * (β/u) * (q:ℝ)^(1+σ)) (f s t)

def factor (K σ : ℝ) := (10^40*K)^(σ/2)

theorem rate (hK : 1 ≤ K) (hβ : 0 < β) (hu : 0 < u) (hσ : 0 < σ)
    (h : Scale K β U u a) :
    a^(1+σ) ≤ factor K σ * a * β^(σ/2)*u^(σ/2) := by
  have ha := h.width.1
  have hk := zero_lt_one.trans_le hK
  have he := rpow_le_rpow (sq_nonneg a) h.usable (half_pos hσ).le
  rw [← rpow_natCast_mul ha.le,Nat.cast_ofNat,show (2:ℝ)*(σ/2) = σ by ring,
    mul_rpow (by positivity) hu.le,mul_rpow (by positivity) hβ.le] at he
  rw [add_comm (1:ℝ),rpow_add_one ha.ne',factor]
  exact (mul_le_mul_of_nonneg_right he ha.le).trans_eq (by ring)

def scalePay (K D σ : ℝ) := 2*10^8*10^18*D*factor K σ

theorem scaled (hK : 1 ≤ K) (hD : 0 < D) (hβ : 0 < β) (hu : 0 < u) (hσ : 0 < σ)
    {q : ℚ} (h : Scale K β U u q) (h' : Scale K β U u (10^18*(q:ℝ)))
    (ht : (q:ℝ) ≤ 1/10^28) (hf : Traversal f)
    (hc : Cuts K D σ β U f) (hi : Strip U u s t) :
    Bound (scalePay K D σ * β^(1+σ/2) * u^(σ/2)) (f s t) := by
  have ha := h.width.1
  have hp : 0 < factor K σ := by unfold factor; positivity
  let B := D*(β/u)*(factor K σ * (10^18*(q:ℝ))*β^(σ/2)*u^(σ/2))
  have h₁ (x y : ℝ) (he : Cell U u x y q) : Bound B (f x y) := by
    refine (hc _ _ h x y he).le (mul_le_mul_of_nonneg_left
      ((rate hK hβ hu hσ h).trans ?_) (by positivity)) fun _ _ => le_rfl
    gcongr
    exact le_mul_of_one_le_left ha.le (by norm_num)
  have h₂ (x y : ℝ) (he : Cell U u x y (10^18*(q:ℝ))) : Bound B (f x y) := by
    have ht' := hc u ((10:ℚ)^18*q)
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] at ht'
    exact (ht' h' x y he).le (mul_le_mul_of_nonneg_left
      (rate hK hβ hu hσ h') (by positivity)) fun _ _ => le_rfl
  have hl := (le_mul_of_one_le_left ha.le hK).trans h.tiny
  refine (two_sizes hf ha ht hl (show 0 ≤ B by unfold B; positivity) hi h₁ h₂).le
    (le_of_eq ?_) fun _ _ => le_rfl
  unfold B scalePay
  rw [add_comm (1:ℝ),rpow_add_one hβ.ne']
  field_simp

theorem choose_width (hK : 10^28 ≤ K) (hβ : 0 < β) (hU : 0 < U)
    (hs : 10^42*K^3*β ≤ U) (hu : u ∈ Icc U (π/2)) :
    ∃ q : ℚ, Scale K β U u q ∧ Scale K β U u (10^18*(q:ℝ)) ∧ (q:ℝ) ≤ 1/10^28 := by
  have hu' := hU.trans_le hu.1
  have hk : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hh : 0 < √(K*β*u) := by positivity
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show √(K*β*u) < 2*√(K*β*u) by linarith only [hh])
  have ha := hh.trans h₁
  have hl := pow_le_pow_left₀ hh.le h₁.le 2
  have hr := pow_le_pow_left₀ ha.le h₂.le 2
  rw [sq_sqrt (by positivity)] at hl
  rw [mul_pow,sq_sqrt (by positivity)] at hr
  have fit (b : ℝ) (hb : (q:ℝ) ≤ b) (hb' : b ≤ 10^18*(q:ℝ)) : Scale K β U u b := by
    have hp := ha.trans_le hb
    have hh' : b^2 ≤ 10^40*K*β*u := by
      have ht := pow_le_pow_left₀ hp.le hb' 2
      rw [mul_pow] at ht
      linarith only [ht,hr,show 0 < K*β*u by positivity]
    have hf : K*b ≤ u/2 := by
      rw [← sq_le_sq₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hh' (sq_nonneg K),
        mul_le_mul_of_nonneg_right (hs.trans hu.1) hu'.le,sq_nonneg u]
    refine ⟨hu,⟨hp,(le_div_iff₀' hk).mpr (hf.trans ?_)⟩,?_,
      hl.trans (pow_le_pow_left₀ ha.le hb 2),hh'⟩
    · linarith only [hu.2,pi_lt_four]
    linarith only [hf,hu']
  have hm := le_mul_of_one_le_left ha.le (by norm_num : (1:ℝ) ≤ 10^18)
  have hq := fit _ le_rfl hm
  exact ⟨q,hq,fit _ hm le_rfl,hq.width.2.trans
    (one_div_le_one_div_of_le (by norm_num) hK)⟩

theorem sum (hK : 10^28 ≤ K) (hD : 0 < D) (hβ : 0 < β) (hσ : 0 < σ)
    (hU : U ∈ Ioc 0 (π/2)) (hs : 10^42*K^3*β ≤ U)
    (hf : Traversal f) (hc : Cuts K D σ β U f) :
    Bound (2*multiplier (σ/2) * (scalePay K D σ * β^(1+σ/2)) * (π/2)^(σ/2)) (f 0 π) := by
  have hk : 1 ≤ K := le_trans (by norm_num) hK
  refine full hf (half_pos hσ) (by unfold scalePay factor; positivity) hU ?_
  intro u hu s t hi
  obtain ⟨q,h,h',ht⟩ := choose_width hK hβ hU.1 hs hu
  exact scaled hk hD hβ (hU.1.trans_le hu.1) hσ h h' ht hf hc hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector
