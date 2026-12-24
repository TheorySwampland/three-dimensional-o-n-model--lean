module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Stir
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The expected change of the cutoff times the difference of the weighted squares.
It is small compared with the scale of the source,
continuity/variable.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color (IsAligned)
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments Energy Moderate conductance)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- The fields of the currents in all directions have common bounds for their moments. -/
theorem exists_fields (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : ∃ m : ℕ → ℝ,
    (∀ (M : ℕ) (k j : Fin 3) (x : Site),
      Moderate ν.toMeasure m fun σ => potentialField M j (fun x => drift β E (x, k) σ) x) ∧
    ∀ (M l : ℕ) (k : Fin 3) (x : Site), 1 ≤ l → l ≤ 2 ^ M →
      Moderate ν.toMeasure m fun σ => (l:ℝ) * pool (side M 0) (fun x => drift β E (x, k) σ) x := by
  choose m₁ h₁ using fun k => (isWhite_drift hβ hν ha k).exists_field
  choose m₂ h₂ using fun k => (isWhite_drift hβ hν ha k).exists_rest
  refine ⟨fun q => ∑ k, (|m₁ k q| + |m₂ k q|), fun M k j x => (h₁ k M j x).mono fun q => ?_,
    fun M l k x hl hM => (h₂ k M l x hl hM).mono fun q => ?_⟩
  · exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun k => |m₁ k q| + |m₂ k q|)
        (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)))
  · exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun k => |m₁ k q| + |m₂ k q|)
        (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)))

theorem bond_beside (x : Site) (k j : Fin 3) :
    ((x + Pi.single j 1, k) : LatticeBond) ∈ Span.near x := by
  have h (k j : Fin 3) : (Pi.single k 1 : Site) j = 0 ∨ (Pi.single k 1 : Site) j = 1 := by
    by_cases h : j = k
    · subst h
      simp
    · simp [h]
  refine Span.mem_near_iff.mpr ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    rcases h j i with h | h <;> rw [h] <;> simp
  · have e : target (x + Pi.single j 1, k) i - x i = (Pi.single j 1 : Site) i +
        (Pi.single k 1 : Site) i := by
      simp only [target, Pi.add_apply]
      ring
    rw [e]
    rcases h j i with h1 | h1 <;> rcases h k i with h2 | h2 <;> rw [h1, h2] <;> simp

section

variable (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν) (hs : Span.HasSpan β E ν n)
  (hr : Retain.HasRetainedSet β E ν t)
include hβ hm he hs hr

/-- The part which the energy pays. -/
theorem exists_slip (L₀ : ℕ) (K : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l → ∀ φ, Mild l K φ → ∀ k : Fin 3,
      ∑ x ∈ box (6 * l), ∫⁻ σ, ‖slip β E n R Q g φ (x, k) σ‖ₑ ∂ν.toMeasure ≤ C * goal R l := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨P, hP⟩ := exists_posts hβ hs hr
  obtain ⟨C₁, hC₁, h1⟩ := exists_energy hβ.le hm he L₀
  obtain ⟨C₄, hC₄, h4⟩ := exists_fourth hβ hm he hs hr L₀
  let κ := ENNReal.ofReal K
  refine ⟨κ * (2 * C₄ + C₁), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hC₄, hC₁⟩), fun R hR Q g hg l hl φ hφ k => ?_⟩
  let S := box (6 * l)
  let L := (l:ℝ≥0∞)⁻¹
  have hU := hm' R hR Q g hg
  let f (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ :=
    rise (conductance β E) (fun x => bulk β E R Q g x σ) (x, k) σ
  let h (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ :=
    ENNReal.ofReal (conductance β E (x, k) σ) *
      (‖bulk β E R Q g (target (x, k)) σ - bulk β E R Q g x σ‖ₑ * ‖posted β E n R Q g (x, k) σ‖ₑ)
  have hf (x : Site) : AEMeasurable (f x) ν.toMeasure :=
    hP.aemeasurable_rise (fun x => (hU x).measurable.aemeasurable) (x, k)
  have hκL : κ * L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr
    (by exact_mod_cast (by omega : l ≠ 0)))
  have h5 : ∑ x ∈ S, ∫⁻ σ, f x σ ∂ν.toMeasure ≤ C₁ * R := by
    rw [← lintegral_finsetSum' _ fun x _ => hf x]
    refine (lintegral_mono fun σ => ?_).trans (h1 R hR Q g hg)
    have h6 := Finset.sum_map S (⟨fun x => (x, k), fun x y h => (Prod.ext_iff.mp h).1⟩ :
      Site ↪ LatticeBond) fun e => rise (conductance β E) (fun x => bulk β E R Q g x σ) e σ
    exact h6.symm.le.trans (sum_le_tsum _)
  have h6 (x : Site) : ∫⁻ σ, ‖slip β E n R Q g φ (x, k) σ‖ₑ ∂ν.toMeasure ≤
      κ * L * (2 * ∫⁻ σ, h x σ ∂ν.toMeasure + ∫⁻ σ, f x σ ∂ν.toMeasure) := by
    refine (lintegral_mono fun σ => slip_le hβ.le hφ (hR.trans hl) n R Q g x k σ).trans
      (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ hκL, lintegral_add_right' _ (hf x), lintegral_const_mul' _ _ (by simp)]
  refine (Finset.sum_le_sum fun x _ => h6 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc _ ≤ κ * L * (2 * (C₄ * ((R:ℝ≥0∞) ^ (1/2 : ℝ) * ((l:ℝ≥0∞) ^ 3 * dense R l) ^ (1/2 : ℝ))) +
        C₁ * R) := mul_le_mul_right (add_le_add (mul_le_mul_right (h4 R hR Q g hg l hl k) _) h5) _
    _ = κ * (2 * C₄ * (L * ((R:ℝ≥0∞) ^ (1/2 : ℝ) * ((l:ℝ≥0∞) ^ 3 * dense R l) ^ (1/2 : ℝ))) +
        C₁ * (L * R)) := by ring
    _ ≤ κ * (2 * C₄ * goal R l + C₁ * goal R l) := mul_le_mul_right (add_le_add
        (mul_le_mul_right (rate_product hR hl) _) (mul_le_mul_right (rate_energy hR hl) _)) _
    _ = _ := by ring

/-- The flux with a random weight which has all moments, with one more inverse radius. -/
theorem exists_flux (L₀ : ℕ) (K : ℝ) (m' : ℕ → ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) → ∀ k : Fin 3,
        ∑ x ∈ box (6 * l), ∫⁻ σ, ‖T x σ‖ₑ * (ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ ^ 2 *
          (2 * (‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ) + ‖posted β E n R Q g (x, k) σ -
            settled β E t R Q g x σ‖ₑ ^ (2:ℝ)))) ∂ν.toMeasure ≤ C * goal R l := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨b₀, B₀, hb₀⟩ := exists_nearby hr
  obtain ⟨C₁, hC₁, h1⟩ := exists_first hβ hm he hs hr L₀ m'
  obtain ⟨C₂, hC₂, h2⟩ := exists_second hβ hm he hs hr L₀ m'
  let κ := ENNReal.ofReal K
  refine ⟨2 * κ * (C₁ + C₂), ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩), fun R hR Q g hg l hl T hT k => ?_⟩
  let L := (l:ℝ≥0∞)⁻¹
  let V (x : Site) (σ : SpinConfiguration N) : ℝ := settled β E t R Q g x σ
  let D (x : Site) (σ : SpinConfiguration N) : ℝ :=
    posted β E n R Q g (x, k) σ - settled β E t R Q g x σ
  have hL : L ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : l ≠ 0))
  have hc : 2 * κ * L ^ 2 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
    ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top hL)
  have hV (x : Site) : AEMeasurable (fun σ => ‖T x σ‖ₑ * ‖V x σ‖ₑ ^ (2:ℝ)) ν.toMeasure :=
    (hT x).measurable.aemeasurable.eNorm.mul
      ((hb₀.moderate (hm' R hR Q g hg) x).measurable.aemeasurable.eNorm.pow_const _)
  have h3 (x : Site) : ∫⁻ σ, ‖T x σ‖ₑ * (κ * L ^ 2 * (2 * (‖V x σ‖ₑ ^ (2:ℝ) +
      ‖D x σ‖ₑ ^ (2:ℝ)))) ∂ν.toMeasure = 2 * κ * L ^ 2 *
        (∫⁻ σ, ‖T x σ‖ₑ * ‖V x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure +
          ∫⁻ σ, ‖T x σ‖ₑ * ‖D x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure) := by
    rw [← lintegral_add_left' (hV x), ← lintegral_const_mul' _ _ hc]
    exact lintegral_congr fun σ => by ring
  refine (Finset.sum_le_sum fun x _ => (h3 x).le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  calc _ ≤ 2 * κ * L ^ 2 * ((l:ℝ≥0∞) ^ 3 * (C₁ * dense R l) + (l:ℝ≥0∞) ^ 3 * (C₂ * dense R l)) :=
        mul_le_mul_right (add_le_add (h1 R hR Q g hg l hl T hT)
          ((h2 R hR Q g hg l hl T hT (fun x => (x, k)) fun x => bond_near x k).trans
            (mul_le_mul_right (mul_le_mul_right (sparse_le_dense hR hl) _) _))) _
    _ = 2 * κ * (C₁ + C₂) * (L ^ 2 * ((l:ℝ≥0∞) ^ 3 * dense R l)) := by ring
    _ ≤ _ := mul_le_mul_right (rate_square hR hl) _

/-- The difference of two parallel values with a random weight which has all moments. -/
theorem exists_turn (L₀ : ℕ) (K : ℝ) (m' : ℕ → ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      (l:ℝ) ≤ 2 * (R:ℝ) ^ (31/10 : ℝ) →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) → ∀ k j : Fin 3,
        ∑ x ∈ box (6 * l), ∫⁻ σ, ‖T x σ‖ₑ * (ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ *
          (2 * (‖posted β E n R Q g (x, k) σ - posted β E n R Q g (x + Pi.single j 1, k) σ‖ₑ *
            ‖settled β E t R Q g x σ‖ₑ) + 2 * (‖posted β E n R Q g (x, k) σ -
              settled β E t R Q g x σ‖ₑ ^ (2:ℝ) + ‖posted β E n R Q g (x + Pi.single j 1, k) σ -
                settled β E t R Q g x σ‖ₑ ^ (2:ℝ)))) ∂ν.toMeasure ≤ C * goal R l := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨b₀, B₀, hb₀⟩ := exists_nearby hr
  obtain ⟨P, hP⟩ := exists_posts hβ hs hr
  obtain ⟨C₂, hC₂, h2⟩ := exists_second hβ hm he hs hr L₀ m'
  obtain ⟨C₃, hC₃, h3⟩ := exists_third hβ hm he hs hr L₀ m'
  let κ := ENNReal.ofReal K
  refine ⟨2 * κ * (C₃ + 4 * C₂), ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
    ENNReal.ofReal_ne_top) (ENNReal.add_ne_top.mpr ⟨hC₃, ENNReal.mul_ne_top (by simp) hC₂⟩),
    fun R hR Q g hg l hl hl' T hT k j => ?_⟩
  let L := (l:ℝ≥0∞)⁻¹
  let V (x : Site) (σ : SpinConfiguration N) : ℝ := settled β E t R Q g x σ
  let w (x : Site) (σ : SpinConfiguration N) : ℝ := posted β E n R Q g (x, k) σ
  let w' (x : Site) (σ : SpinConfiguration N) : ℝ := posted β E n R Q g (x + Pi.single j 1, k) σ
  have hU := hm' R hR Q g hg
  have hL : L ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : l ≠ 0))
  have hc : 2 * κ * L ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hL
  have mT (x : Site) := (hT x).measurable.aemeasurable.eNorm
  have mV (x : Site) : AEMeasurable (V x) ν.toMeasure :=
    (hb₀.moderate hU x).measurable.aemeasurable
  have mw (e : LatticeBond) : AEMeasurable (posted β E n R Q g e) ν.toMeasure :=
    (posted_moderate hP hU e).measurable.aemeasurable
  have m1 (x : Site) : AEMeasurable (fun σ => ‖T x σ‖ₑ * (‖w x σ - w' x σ‖ₑ * ‖V x σ‖ₑ))
      ν.toMeasure := (mT x).mul (((mw _).sub (mw _)).eNorm.mul (mV x).eNorm)
  have m2 (x : Site) : AEMeasurable (fun σ => ‖T x σ‖ₑ * ‖w x σ - V x σ‖ₑ ^ (2:ℝ)) ν.toMeasure :=
    (mT x).mul (((mw _).sub (mV x)).eNorm.pow_const _)
  have h4 (x : Site) : ∫⁻ σ, ‖T x σ‖ₑ * (κ * L * (2 * (‖w x σ - w' x σ‖ₑ * ‖V x σ‖ₑ) +
      2 * (‖w x σ - V x σ‖ₑ ^ (2:ℝ) + ‖w' x σ - V x σ‖ₑ ^ (2:ℝ)))) ∂ν.toMeasure = 2 * κ * L *
        (∫⁻ σ, ‖T x σ‖ₑ * (‖w x σ - w' x σ‖ₑ * ‖V x σ‖ₑ) ∂ν.toMeasure +
          (∫⁻ σ, ‖T x σ‖ₑ * ‖w x σ - V x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure +
            ∫⁻ σ, ‖T x σ‖ₑ * ‖w' x σ - V x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure)) := by
    rw [← lintegral_add_left' (m2 x), ← lintegral_add_left' (m1 x), ← lintegral_const_mul' _ _ hc]
    exact lintegral_congr fun σ => by ring
  refine (Finset.sum_le_sum fun x _ => (h4 x).le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  calc _ ≤ 2 * κ * L * (C₃ * ((R:ℝ≥0∞) ^ (1/2 : ℝ) * ((l:ℝ≥0∞) ^ 3 * dense R l) ^ (1/2 : ℝ)) +
        ((l:ℝ≥0∞) ^ 3 * (C₂ * sparse R l) + (l:ℝ≥0∞) ^ 3 * (C₂ * sparse R l))) :=
        mul_le_mul_right (add_le_add
          (h3 R hR Q g hg l hl T hT (fun x => (x, k)) (fun x => (x + Pi.single j 1, k))
            (fun x => bond_near x k) fun x => bond_beside x k j)
          (add_le_add (h2 R hR Q g hg l hl T hT (fun x => (x, k)) fun x => bond_near x k)
            (h2 R hR Q g hg l hl T hT (fun x => (x + Pi.single j 1, k))
              fun x => bond_beside x k j))) _
    _ = 2 * κ * (C₃ * (L * ((R:ℝ≥0∞) ^ (1/2 : ℝ) * ((l:ℝ≥0∞) ^ 3 * dense R l) ^ (1/2 : ℝ))) +
        2 * C₂ * (L * ((l:ℝ≥0∞) ^ 3 * sparse R l))) := by ring
    _ ≤ 2 * κ * (C₃ * goal R l + 2 * C₂ * (2 * goal R l)) := mul_le_mul_right (add_le_add
        (mul_le_mul_right (rate_product hR hl) _)
          (mul_le_mul_right (rate_replace hR hl hl') _)) _
    _ = _ := by ring

end

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
