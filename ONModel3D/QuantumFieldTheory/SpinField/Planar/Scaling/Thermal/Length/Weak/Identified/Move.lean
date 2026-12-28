module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Small

/-! Transfer the lower mass of a separated label pair to a contracted graph at the actual remaining radii. The free row and four-point estimates are kept on exactly the same set of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian Bridge Arrival StatisticalMechanics.PhaseDiagram
open Chain.Signed (environment)
open Thermal.Ring (identify)
open Current.Twist.Row.Jump (four_formula)
open Current.Twist.Row.Label.Diagonal (Spread FreeBounds bounded_density)
open Scaling.Collision.Fusion (B)
open XY (freeState)

namespace Identified

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq I]

theorem four_mono (g : Bridge.Graph V E) (π : V → I) (q : I → ℝ) (x u v : V) :
    four g u v x x (q ∘ π) ≤ four (identify g π) (π u) (π v) (π x) (π x) q := by
  have h := Exterior.identified_mono (environment g (q ∘ π)) π x u v
  simp only [four_formula,Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul] at h
  rw [four_formula,four_formula]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {D U W : Finset Site} {P : Site → V} {π : V → I}
    {g : Bridge.Graph V E} {q : I → ℝ} {β : Band} {i : Site} {K J m b : ℝ}

theorem spread (hJ : 0 < J) (hk : 2*J ≤ K) (hm : 0 ≤ m)
    (h : Spread g (q ∘ π) D P U J m b i W)
    (hf : FreeBounds β J m b i W)
    (h₂ : ∀ u ∈ W, response (identify g π) q (π (P u)) (π (P i)) ≤
      2 * spinTwoPoint (XY.freeState β) (i-u))
    (h₄ : ∀ u ∈ W, ∀ v ∈ W,
      four (identify g π) (π (P u)) (π (P v)) (π (P i)) (π (P i)) q ≤ K*m*b) :
    Spread (identify g π) q D (π ∘ P) U K m b i W := by
  refine ⟨h.inside,h.cover,?_,h₄,?_⟩
  · intro u hu
    refine (h₂ u hu).trans ((mul_le_mul_of_nonneg_left (hf.leg u hu) zero_le_two).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk hm
  have hh : J ≤ K := (le_mul_of_one_le_left hJ.le one_le_two).trans hk
  exact h.mass.trans (mul_le_mul hh
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => four_mono g π q (P i) (P u) (P v))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg ..) (hJ.le.trans hh))

variable {s t d : ℕ} {ρ F : ℝ}

def constant (ρ F : ℝ) (d : ℕ) := F * ((2:ℝ)^d)^ρ

theorem constant_one (hρ : 0 ≤ ρ) (hF : 1 ≤ F) (d : ℕ) : 1 ≤ constant ρ F d :=
  one_le_mul_of_one_le_of_one_le hF (Real.one_le_rpow (one_le_pow₀ one_le_two) hρ)

theorem restrict (hρ : 0 ≤ ρ) (β : Band) (hs : 0 < s) (ht : s ≤ t) (hT : t ≤ 2^d*s)
    (hF : 1 ≤ F) (hr : Charge.Regular (B (freeState β)) (-ρ) F t) :
    B (freeState β) s ≤ constant ρ F d * B (freeState β) t ∧
      Charge.Regular (B (freeState β)) (-ρ) (constant ρ F d) s := by
  have hp := hs.trans_le ht
  have hh := Return.Active.band β
  have hf := zero_lt_one.trans_le hF
  have he : ((t:ℝ) / s)^ρ ≤ ((2:ℝ)^d)^ρ :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hT))
      hρ
  have aux (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ s) :
      B (freeState β) r ≤ constant ρ F d * ((r:ℝ)/s)^(-ρ) * B (freeState β) t := by
    have hz : ((r:ℝ)/t)^(-ρ) =
        ((t:ℝ)/s)^ρ * ((r:ℝ)/s)^(-ρ) := by
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow, inv_div, inv_div,
        ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ (by positivity)]
    refine (hr r h₁ (h₂.trans ht)).trans ?_
    rw [hz, ← mul_assoc F]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hf.le) (by positivity)) (hh.amplitude_pos _).le
  constructor
  · simpa only [div_self (show (s:ℝ) ≠ 0 by positivity),Real.one_rpow,mul_one] using aux s hs le_rfl
  intro r h₁ h₂
  refine (aux r h₁ h₂).trans ?_
  exact mul_le_mul_of_nonneg_left (hh.amplitude_antitone ht)
    (mul_nonneg (zero_le_one.trans (constant_one hρ hF d)) (by positivity))

theorem bounded {e : ℝ} (he : 0 < e) (d : ℕ) :
    ∃ K > (0:ℝ), ∀ (β : Band) (j : ℕ), j ≤ d →
      1 ≤ K * (e * level β (2^j)^2) * B (freeState β) (2^j) := by
  let T := (2:ℕ)^d
  let b := Critical.Drop.axial (freeState (betaChi / 2)) T ^ 2
  have hb : 0 < b := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  have ht : 1 ≤ T := one_le_pow₀ one_le_two
  let p := e * (1/(T:ℝ)^3) * b
  have hp : 0 < p := by unfold p; positivity
  refine ⟨1/p,by positivity,?_⟩
  intro β j hj
  have hT : (2:ℕ)^j ≤ T := Nat.pow_le_pow_right (by decide) hj
  have h := bounded_density β (one_le_pow₀ one_le_two) hT
  have hu : p ≤ e * level β (2^j)^2 * B (freeState β) (2^j) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ he.le)
      (Ratio.floor β.property hT) hb.le (mul_nonneg he.le (sq_nonneg _))
    rw [level_sq (in_band β.property)]
    exact h.1
  rw [mul_assoc]
  exact (div_mul_cancel₀ 1 hp.ne').ge.trans (mul_le_mul_of_nonneg_left hu (by positivity))

end Identified
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
