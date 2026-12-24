module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Stirred
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The expected change of the cutoff is at most a constant times the scale of the
source and a negative power of the relative radius,
continuity/scalar-variance/shell.md (17). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color hiding climb rise excess
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments Energy Moderate conductance)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem measurable_stir (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (Q : Finset Site) (g φ : Site → ℝ)
    (e : LatticeBond) : Measurable (stir β R E Q g φ e) :=
  (((measurable_rate hβ E _ _).mul ((Walk.measurable_pot hβ R E Q g _).pow_const 2)).sub
    ((measurable_rate hβ E _ _).mul ((Walk.measurable_pot hβ R E Q g _).pow_const 2))).const_mul _

/-- The expected change of the cutoff. -/
theorem exists_stir (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hm : Moments β E ν)
    (he : Energy β E ν) (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) (L₀ : ℕ)
    (K : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
        (l:ℝ) ≤ 2 * (R:ℝ) ^ (31/10 : ℝ) → ∀ φ, Mild l K φ → (∀ x, φ x ≠ 0 → ‖x‖ ≤ 4 * l) →
          ∫⁻ σ, ‖∑ e ∈ box (6 * l) ×ˢ (Finset.univ : Finset (Fin 3)), stir β R E Q g φ e σ‖ₑ
            ∂ν.toMeasure ≤ C * goal R l := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨P, hP⟩ := exists_posts hβ hs hr
  obtain ⟨b₀, B₀, hb₀⟩ := exists_nearby hr
  obtain ⟨m', hz, hρ⟩ := exists_fields hβ hν ha
  obtain ⟨C₁, hC₁, h1⟩ := exists_slip hβ hm he hs hr L₀ K
  obtain ⟨C₂, hC₂, h2⟩ := exists_flux hβ hm he hs hr L₀ K m'
  obtain ⟨C₃, hC₃, h3⟩ := exists_turn hβ hm he hs hr L₀ K m'
  refine ⟨3 * (C₁ + (3 * (C₂ + C₃) + C₂)), ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨hC₁, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hC₂, hC₃⟩),
      hC₂⟩⟩), fun R hR Q g hg l hl hl' φ hφ hφ' => ?_⟩
  have hl1 : 1 ≤ l := hR.trans hl
  have hl0 : (l:ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have hU := hm' R hR Q g hg
  let M := l
  have hM : l ≤ 2 ^ M := Nat.lt_two_pow_self.le
  let z (k j : Fin 3) (x : Site) (σ : SpinConfiguration N) : ℝ :=
    potentialField M j (fun x => drift β E (x, k) σ) x
  let ρ (k : Fin 3) (x : Site) (σ : SpinConfiguration N) : ℝ :=
    pool (side M 0) (fun x => drift β E (x, k) σ) x
  let w (e : LatticeBond) (σ : SpinConfiguration N) : ℝ := posted β E n R Q g e σ
  let V (x : Site) (σ : SpinConfiguration N) : ℝ := settled β E t R Q g x σ
  let h (k : Fin 3) (x : Site) (σ : SpinConfiguration N) : ℝ := flux φ (fun e => w e σ) k x
  let κ := ENNReal.ofReal K
  let L := (l:ℝ≥0∞)⁻¹
  have mw (e : LatticeBond) : AEMeasurable (w e) ν.toMeasure :=
    (posted_moderate hP hU e).measurable.aemeasurable
  have mV (x : Site) : AEMeasurable (V x) ν.toMeasure :=
    (hb₀.moderate hU x).measurable.aemeasurable
  have mh (k : Fin 3) (x : Site) : AEMeasurable (h k x) ν.toMeasure :=
    ((mw _).pow_const 2).const_mul _
  have mz (k j : Fin 3) (x : Site) : AEMeasurable (z k j x) ν.toMeasure :=
    (hz M k j x).measurable.aemeasurable
  have mρ' (k : Fin 3) (x : Site) : AEMeasurable (fun σ => (l:ℝ) * ρ k x σ) ν.toMeasure :=
    (hρ M l k x hl1 hM).measurable.aemeasurable
  have hρe (k : Fin 3) (x : Site) (σ : SpinConfiguration N) :
      ‖ρ k x σ‖ₑ = L * ‖(l:ℝ) * ρ k x σ‖ₑ := by
    have h5 : ρ k x σ = (l:ℝ)⁻¹ * ((l:ℝ) * ρ k x σ) := (inv_mul_cancel_left₀ hl0 _).symm
    conv_lhs => rw [h5]
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (l:ℝ)⁻¹, abs_of_nonneg (by positivity), ← inv_eq hl1]
  have mρ (k : Fin 3) (x : Site) : AEMeasurable (ρ k x) ν.toMeasure := by
    refine ((mρ' k x).const_mul (l:ℝ)⁻¹).congr (.of_forall fun σ => ?_)
    exact inv_mul_cancel_left₀ hl0 _
  have ms (k : Fin 3) (x : Site) : AEMeasurable (slip β E n R Q g φ (x, k)) ν.toMeasure :=
    (measurable_stir hβ.le R E Q g φ (x, k)).aemeasurable.sub
      ((measurable_drift hβ.le E (x, k)).aemeasurable.mul (mh k x))
  -- the three kinds of terms
  have t1 (k : Fin 3) : ∑ x ∈ box (6 * l), ∫⁻ σ, ‖slip β E n R Q g φ (x, k) σ‖ₑ ∂ν.toMeasure ≤
      C₁ * goal R l := h1 R hR Q g hg l hl φ hφ k
  have mA (k : Fin 3) (x : Site) : AEMeasurable (fun σ => κ * L ^ 2 *
      (2 * (‖V x σ‖ₑ ^ (2:ℝ) + ‖w (x, k) σ - V x σ‖ₑ ^ (2:ℝ)))) ν.toMeasure :=
    ((((mV x).eNorm.pow_const _).add (((mw _).sub (mV x)).eNorm.pow_const _)).const_mul _).const_mul _
  have t2 (k j : Fin 3) : ∑ x ∈ box (6 * l), ∫⁻ σ, ‖z k j x σ *
      (h k x σ - h k (x + Pi.single j 1) σ)‖ₑ ∂ν.toMeasure ≤ (C₂ + C₃) * goal R l := by
    let A (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ := κ * L ^ 2 *
      (2 * (‖V x σ‖ₑ ^ (2:ℝ) + ‖w (x, k) σ - V x σ‖ₑ ^ (2:ℝ)))
    let D (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ := κ * L *
      (2 * (‖w (x, k) σ - w (x + Pi.single j 1, k) σ‖ₑ * ‖V x σ‖ₑ) +
        2 * (‖w (x, k) σ - V x σ‖ₑ ^ (2:ℝ) + ‖w (x + Pi.single j 1, k) σ - V x σ‖ₑ ^ (2:ℝ)))
    have h5 (x : Site) : ∫⁻ σ, ‖z k j x σ * (h k x σ - h k (x + Pi.single j 1) σ)‖ₑ ∂ν.toMeasure ≤
        ∫⁻ σ, ‖z k j x σ‖ₑ * A x σ ∂ν.toMeasure + ∫⁻ σ, ‖z k j x σ‖ₑ * D x σ ∂ν.toMeasure := by
      have h6 : AEMeasurable (fun σ => ‖z k j x σ‖ₑ * A x σ) ν.toMeasure :=
        (mz k j x).eNorm.mul (mA k x)
      rw [← lintegral_add_left' h6]
      refine lintegral_mono fun σ => ?_
      rw [eNorm_mul, ← mul_add]
      exact mul_le_mul_right (flux_sub_le hφ hl1 (fun e => w e σ) (fun x => V x σ) k j x) _
    refine (Finset.sum_le_sum fun x _ => h5 x).trans ?_
    rw [Finset.sum_add_distrib, add_mul]
    exact add_le_add (h2 R hR Q g hg l hl (z k j) (hz M k j) k)
      (h3 R hR Q g hg l hl hl' (z k j) (hz M k j) k j)
  have t3 (k : Fin 3) : ∑ x ∈ box (6 * l), ∫⁻ σ, ‖ρ k x σ * h k x σ‖ₑ ∂ν.toMeasure ≤
      C₂ * goal R l := by
    refine (Finset.sum_le_sum fun x _ => lintegral_mono fun σ => ?_).trans
      (h2 R hR Q g hg l hl (fun x σ => (l:ℝ) * ρ k x σ) (fun x => hρ M l k x hl1 hM) k)
    rw [eNorm_mul, hρe]
    refine (mul_le_mul_right (flux_le hφ hl1 (fun e => w e σ) (fun x => V x σ) k x)
      _).trans (le_of_eq ?_)
    ring
  -- the sum
  have hpt (σ : SpinConfiguration N) : ‖∑ e ∈ box (6 * l) ×ˢ (Finset.univ : Finset (Fin 3)),
      stir β R E Q g φ e σ‖ₑ ≤ ∑ k : Fin 3, (∑ x ∈ box (6 * l), ‖slip β E n R Q g φ (x, k) σ‖ₑ +
        (∑ j : Fin 3, ∑ x ∈ box (6 * l), ‖z k j x σ * (h k x σ - h k (x + Pi.single j 1) σ)‖ₑ +
          ∑ x ∈ box (6 * l), ‖ρ k x σ * h k x σ‖ₑ)) := by
    rw [sum_stir hl1 hφ' M n R Q g σ]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (eNorm_add_le _ _).trans
      (add_le_add (eNorm_sum_le _ _) ((eNorm_add_le _ _).trans (add_le_add
        ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => eNorm_sum_le _ _))
          (eNorm_sum_le _ _)))))
  have a1 (k : Fin 3) : AEMeasurable (fun σ => ∑ x ∈ box (6 * l),
      ‖slip β E n R Q g φ (x, k) σ‖ₑ) ν.toMeasure :=
    Finset.aemeasurable_fun_sum _ fun x _ => (ms k x).eNorm
  have a2 (k j : Fin 3) (x : Site) : AEMeasurable (fun σ => ‖z k j x σ *
      (h k x σ - h k (x + Pi.single j 1) σ)‖ₑ) ν.toMeasure :=
    ((mz k j x).mul ((mh k x).sub (mh k _))).eNorm
  have a3 (k : Fin 3) (x : Site) : AEMeasurable (fun σ => ‖ρ k x σ * h k x σ‖ₑ) ν.toMeasure :=
    ((mρ k x).mul (mh k x)).eNorm
  have a4 (k j : Fin 3) : AEMeasurable (fun σ => ∑ x ∈ box (6 * l), ‖z k j x σ *
      (h k x σ - h k (x + Pi.single j 1) σ)‖ₑ) ν.toMeasure :=
    Finset.aemeasurable_fun_sum _ fun x _ => a2 k j x
  have a5 (k : Fin 3) : AEMeasurable (fun σ => ∑ j : Fin 3, ∑ x ∈ box (6 * l), ‖z k j x σ *
      (h k x σ - h k (x + Pi.single j 1) σ)‖ₑ) ν.toMeasure :=
    Finset.aemeasurable_fun_sum _ fun j _ => a4 k j
  have a6 (k : Fin 3) : AEMeasurable (fun σ => ∑ x ∈ box (6 * l), ‖ρ k x σ * h k x σ‖ₑ)
      ν.toMeasure := Finset.aemeasurable_fun_sum _ fun x _ => a3 k x
  have a7 (k : Fin 3) : AEMeasurable (fun σ => ∑ x ∈ box (6 * l), ‖slip β E n R Q g φ (x, k) σ‖ₑ +
      (∑ j : Fin 3, ∑ x ∈ box (6 * l), ‖z k j x σ * (h k x σ - h k (x + Pi.single j 1) σ)‖ₑ +
        ∑ x ∈ box (6 * l), ‖ρ k x σ * h k x σ‖ₑ)) ν.toMeasure := (a1 k).add ((a5 k).add (a6 k))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum' _ fun k _ => a7 k]
  refine (Finset.sum_le_card_nsmul _ _ ((C₁ + (3 * (C₂ + C₃) + C₂)) * goal R l)
    fun k _ => ?_).trans (le_of_eq ?_)
  · rw [lintegral_add_left' (a1 k), lintegral_add_left' (a5 k),
      lintegral_finsetSum' _ fun x _ => (ms k x).eNorm, lintegral_finsetSum' _ fun j _ => a4 k j,
      lintegral_finsetSum' _ fun x _ => a3 k x, add_mul, add_mul]
    refine add_le_add (t1 k) (add_le_add ?_ (t3 k))
    refine (Finset.sum_le_card_nsmul _ _ ((C₂ + C₃) * goal R l) fun j _ => ?_).trans (le_of_eq ?_)
    · rw [lintegral_finsetSum' _ fun x _ => a2 k j x]
      exact t2 k j
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
