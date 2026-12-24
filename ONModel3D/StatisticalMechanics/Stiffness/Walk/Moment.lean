module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Potential
import ONModel3D.StatisticalMechanics.Stiffness.Strip.Translate
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Outside
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Power
import ONModel3D.StatisticalMechanics.Stiffness.Mark.Gibbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! All moments of the marked potential at one site, uniformly in the scale and in the
source. The translations of a source in a larger box turn the moments in boxes into
moments at one site, and the power tails of the heights remove the weight,
continuity/variable.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Retain (HasRetainedSet)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal InnerProductSpace

variable {N : ℕ+} {β t R : ℝ} {E : Axes N} {x y z : Site} {n : ℕ} {η : SpinConfiguration N}
  {Q Q' : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem pot_mono (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (h : Q ⊆ Q') (x : Site)
    (η : SpinConfiguration N) : pot β R E Q 1 x η ≤ pot β R E Q' 1 x η := by
  have ha := amplitude_nonneg' E.p η
  rw [pot, pot, potential_eq, potential_eq]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (height_nonneg hβ le_rfl ha x))
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun y _ _ =>
    mul_nonneg (excess_nonneg hβ le_rfl ha x y) zero_le_one

theorem speed_shift (hβ : 0 ≤ β) (E : Axes N) (c x : Site) (η : SpinConfiguration N) :
    speed β E x (shift c η) = speed β E (c + x) η := by
  have h (v : SpinSpace N) : magnet β 0 (amplitude v (shift c η)) x =
      magnet β 0 (amplitude v η) (c + x) :=
    Retain.magnet_shift hβ (amplitude_nonneg' v η) 0 c x
  rw [speed, speed, h, h]

theorem weighed_shift (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (E : Axes N) (R : ℕ)
    (Q : Finset Site) (a : ℕ) (c x : Site) :
    weighed β R E ν (move c Q) 1 a (c + x) = weighed β R E ν Q 1 a x := by
  have hm : Measurable fun η => ENNReal.ofReal (speed β E x η) *
      ENNReal.ofReal (pot β R E Q 1 x η ^ a) := (measurable_speed hβ E x).ennreal_ofReal.mul
    ((measurable_pot hβ R E Q 1 x).pow_const a).ennreal_ofReal
  refine Eq.trans (lintegral_congr fun η => ?_) ((Cut.shade_shift (E := E) ht c).lintegral_comp hm)
  have h1 : pot β R E (move c Q) 1 (c + x) η = pot β R E Q 1 x (shift c η) :=
    Strip.bulk_shift hβ E R Q c x η
  rw [h1, ← speed_shift hβ E c x η]
  rfl

theorem move_box_subset {c : Site} (hc : c ∈ box n) {l : ℕ} (hQ : Q ⊆ box l) :
    move c Q ⊆ box (l + n) := fun y hy => by
  rw [show y = c + (y - c) by abel, mem_move] at hy
  have h1 := (Pressure.box_mem_iff _ _).mp (hQ hy)
  have h2 := (Pressure.box_mem_iff _ _).mp hc
  refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
  have h3 := h1 j
  have h4 := h2 j
  simp only [Pi.sub_apply] at h3
  push_cast
  omega

/-- The weighted moments at one site. -/
theorem exists_weighed_le (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : HasRetainedSet β E ν t) (L : ℕ) {a : ℕ} (ha1 : 1 ≤ a) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R : ℕ) (Q : Finset Site) (x : Site), 1 ≤ R → Q ⊆ box (L * R) →
        weighed β R E ν Q 1 (a + 1) x ≤ ENNReal.ofReal C := by
  obtain ⟨M, hM, hheap⟩ := exists_heap_le hβ hν ha ht ha1 (L + 1)
  refine ⟨M * (L + 1) ^ 3, by positivity, fun R Q x hR hQ => ?_⟩
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  let n := L * R + R
  have hn : 1 ≤ n := by simp only [n]; omega
  have h1 := hheap R (box n) 1 n hR1 hn (by simp only [n]; push_cast; linarith)
    (fun _ => ⟨zero_le_one, le_rfl⟩) subset_rfl
  have hc0 : ((box R).card : ℝ≥0∞) ≠ 0 := by
    rw [Pressure.box_card]
    exact_mod_cast pow_ne_zero 3 (by omega)
  have h2 : (box R).card * weighed β R E ν Q 1 (a + 1) x ≤
      (box R).card * ENNReal.ofReal (M * (L + 1) ^ 3) := by
    calc _ = ∑ c ∈ box R, weighed β R E ν (move c Q) 1 (a + 1) (c + x) := by
          simp only [weighed_shift hβ.le hν.stationary E R Q (a + 1)]
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ box R, weighed β R E ν (box n) 1 (a + 1) (c + x) := by
          refine Finset.sum_le_sum fun c hc => lintegral_mono fun η => mul_le_mul_right
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (pot_nonneg hβ.le (fun _ => zero_le_one)
              R E _ η) (pot_mono hβ.le R E (move_box_subset hc hQ) _ η) _)) _
      _ = ∑ y ∈ move x (box R), weighed β R E ν (box n) 1 (a + 1) y := by
          rw [move, Finset.sum_map]
          exact Finset.sum_congr rfl fun c _ => congrArg _ (add_comm c x)
      _ ≤ ∑ y ∈ move x (box n), weighed β R E ν (box n) 1 (a + 1) y :=
          Finset.sum_le_sum_of_subset (ball_mono x (Nat.le_add_left R (L * R)))
      _ ≤ heap β R E ν (box n) 1 (a + 1) n := le_iSup (fun z =>
          ∑ y ∈ move z (box n), weighed β R E ν (box n) 1 (a + 1) y) x
      _ ≤ ENNReal.ofReal M * (box n).card := h1
      _ ≤ _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hM,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Pressure.box_card, Pressure.box_card]
          simp only [n]
          push_cast
          have h3 : 2 * ((L:ℝ) * R + R) + 1 ≤ (L + 1) * (2 * R + 1) := by
            nlinarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
          calc M * (2 * ((L:ℝ) * R + R) + 1) ^ 3 ≤ M * ((L + 1) * (2 * R + 1)) ^ 3 := by gcongr
            _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right hc0 (ENNReal.natCast_ne_top _)).mp h2

/-- A power without weight is paid by a higher power with weight and by negative
powers of the two heights. -/
theorem pow_le_weight {u v h₁ h₂ : ℝ} {q k : ℕ} (hk : 1 ≤ k) (hu : 0 ≤ u) (h1 : 0 < h₁)
    (h2 : 0 < h₂) (hv : h₁ * h₂ ≤ v) : u ^ q ≤ v * u ^ (q + k) +
      (h₁ ^ (-(2 * (q / k : ℝ))) + h₂ ^ (-(2 * (q / k : ℝ)))) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  let s : ℝ := q / k
  have hs : 0 ≤ s := by positivity
  let m := min h₁ h₂
  have hm : 0 < m := lt_min h1 h2
  have hmv : m ^ 2 ≤ v := by
    refine le_trans ?_ hv
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm.le h1.le
  have hv0 : 0 < v := (by positivity : (0:ℝ) < m ^ 2).trans_le hmv
  have hmin : m ^ (-(2 * s)) ≤ h₁ ^ (-(2 * s)) + h₂ ^ (-(2 * s)) := by
    rcases min_choice h₁ h₂ with h | h
    · simp only [m, h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg h2.le _)
    · simp only [m, h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg h1.le _)
  rcases le_total 1 (v * u ^ k) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (add_nonneg (Real.rpow_nonneg h1.le _)
      (Real.rpow_nonneg h2.le _)))
    calc u ^ q = 1 * u ^ q := (one_mul _).symm
      _ ≤ v * u ^ k * u ^ q := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ hmin
    have h3 : u ^ k ≤ (m ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hmv (pow_nonneg hu k)).trans h
    calc u ^ q = (u ^ k) ^ s := by
          rw [← Real.rpow_natCast u k, ← Real.rpow_mul hu, ← Real.rpow_natCast u q]
          congr 1
          simp only [s]
          field_simp
      _ ≤ ((m ^ 2)⁻¹) ^ s := Real.rpow_le_rpow (pow_nonneg hu k) h3 hs
      _ = m ^ (-(2 * s)) := by
          rw [← Real.rpow_natCast m 2, ← Real.rpow_neg hm.le, ← Real.rpow_mul hm.le]
          congr 1
          push_cast
          ring

/-- All moments of the potential at one site are bounded. -/
theorem moments (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : HasRetainedSet β E ν t) : Compact.Moments β E ν := by
  intro L q
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨1, fun R _ Q g _ x => ⟨(measurable_pot hβ.le R E Q g x).aestronglyMeasurable, ?_, ?_⟩⟩
    · simp only [pow_zero]
      exact integrable_const _
    · simp
  obtain ⟨c₁, hc₁, h₁⟩ := Stem.exists_height_moment (u := Local.axisP E) E.two_le hβ hν ha.positive
  obtain ⟨c₂, hc₂, h₂⟩ := Stem.exists_height_moment (u := Local.axisQ E) E.two_le hβ hν
    (ha.equal ▸ ha.positive)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * q / min c₁ c₂)
  have hcm : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hk0 : (0:ℝ) < k := (by positivity : (0:ℝ) < 2 * q / min c₁ c₂).trans hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  let s : ℝ := 2 * (q / k : ℝ)
  have hs : 0 < s := by positivity
  have hsc : s < min c₁ c₂ := by
    rw [div_lt_iff₀ hcm] at hk
    have h3 : s = 2 * q / k := by simp only [s]; ring
    rw [h3, div_lt_iff₀ hk0]
    linarith
  obtain ⟨D₁, hD₁⟩ := h₁ s hs (hsc.trans_le (min_le_left _ _))
  obtain ⟨D₂, hD₂⟩ := h₂ s hs (hsc.trans_le (min_le_right _ _))
  obtain ⟨M, hM, hw⟩ := exists_weighed_le hβ hν ha ht L (a := q + k - 1) (by omega)
  rw [show q + k - 1 + 1 = q + k by omega] at hw
  refine ⟨M + (|D₁| + |D₂|), fun R hR Q g hg x => ?_⟩
  have hum := measurable_pot hβ.le R E Q g x
  have hUm := measurable_pot hβ.le R E Q 1 x
  let H₁ (σ : SpinConfiguration N) := height β 0 (amplitude E.p σ) x ^ (-s)
  let H₂ (σ : SpinConfiguration N) := height β 0 (amplitude E.q σ) x ^ (-s)
  have hH₁ : Measurable H₁ := (measurable_height hβ.le 0 (Local.axisP E) x).pow_const _
  have hH₂ : Measurable H₂ := (measurable_height hβ.le 0 (Local.axisQ E) x).pow_const _
  have hH₁0 (σ : SpinConfiguration N) : 0 ≤ H₁ σ :=
    Real.rpow_nonneg (height_nonneg hβ.le le_rfl (amplitude_nonneg' _ _) x) _
  have hH₂0 (σ : SpinConfiguration N) : 0 ≤ H₂ σ :=
    Real.rpow_nonneg (height_nonneg hβ.le le_rfl (amplitude_nonneg' _ _) x) _
  have hle (σ : SpinConfiguration N) : |pot β R E Q g x σ| ≤ pot β R E Q 1 x σ :=
    abs_potential_le hβ.le le_rfl (amplitude_nonneg' _ _) (fun y _ => hg.bound y) R x
  have hU0 := pot_nonneg (Q := Q) (g := 1) hβ.le (fun _ => zero_le_one) R E x
  have hi₁ : Integrable H₁ ν.toMeasure := (hD₁ x).1
  have hi₂ : Integrable H₂ ν.toMeasure := (hD₂ x).1
  have hl₁ : ∫⁻ η, ENNReal.ofReal (H₁ η) ∂(shade E ν).toMeasure ≤ ENNReal.ofReal |D₁| := by
    rw [lintegral_shade E ν hH₁ fun σ => by simp only [H₁, amplitude_p_cover],
      ← ofReal_integral_eq_lintegral_ofReal hi₁ (.of_forall hH₁0)]
    exact ENNReal.ofReal_le_ofReal ((hD₁ x).2.trans (le_abs_self _))
  have hl₂ : ∫⁻ η, ENNReal.ofReal (H₂ η) ∂(shade E ν).toMeasure ≤ ENNReal.ofReal |D₂| := by
    rw [lintegral_shade E ν hH₂ fun σ => by simp only [H₂, amplitude_q_cover],
      ← ofReal_integral_eq_lintegral_ofReal hi₂ (.of_forall hH₂0)]
    exact ENNReal.ofReal_le_ofReal ((hD₂ x).2.trans (le_abs_self _))
  have hbound : ∫⁻ η, ENNReal.ofReal (|pot β R E Q g x η| ^ q) ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (M + (|D₁| + |D₂|)) := by
    refine le_trans (b := ∫⁻ η, (ENNReal.ofReal (speed β E x η) *
      ENNReal.ofReal (pot β R E Q 1 x η ^ (q + k)) + (ENNReal.ofReal (H₁ η) +
        ENNReal.ofReal (H₂ η))) ∂(shade E ν).toMeasure) (lintegral_mono_ae ?_) ?_
    · filter_upwards [ae_inner hβ hν ha] with η hη
      have h3 := (inner_amplitude hη x).1
      have h4 := (inner_amplitude hη x).2
      have h5 : height β 0 (amplitude E.p η) x * height β 0 (amplitude E.q η) x ≤ speed β E x η := by
        have h6 := amplitude_le_one E η x
        have h7 := (hη x).2.2.1.le
        have h8 := (hη x).2.2.2.le
        exact mul_le_mul (mul_le_of_le_one_left h7 h6.1) (mul_le_of_le_one_left h8 h6.2)
          (mul_nonneg h4.le h8) h7
      rw [← ENNReal.ofReal_mul (speed_nonneg hβ.le E x η), ← ENNReal.ofReal_add (hH₁0 η) (hH₂0 η),
        ← ENNReal.ofReal_add (mul_nonneg (speed_nonneg hβ.le E x η) (pow_nonneg (hU0 η) _))
          (add_nonneg (hH₁0 η) (hH₂0 η))]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) (hle η) q).trans ?_)
      exact pow_le_weight hk1 (hU0 η) (mul_pos h3 (hη x).2.2.1) (mul_pos h4 (hη x).2.2.2) h5
    · have hm : Measurable fun η => ENNReal.ofReal (speed β E x η) *
          ENNReal.ofReal (pot β R E Q 1 x η ^ (q + k)) :=
        (measurable_speed hβ.le E x).ennreal_ofReal.mul (hUm.pow_const _).ennreal_ofReal
      rw [lintegral_add_left hm, lintegral_add_left hH₁.ennreal_ofReal,
        ENNReal.ofReal_add hM (by positivity), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add (hw R Q x hR hg.inside) (add_le_add hl₁ hl₂)
  rw [lintegral_shade E ν (hum.abs.pow_const q) fun σ => by rw [pot_cover]] at hbound
  have h3 := integral_le_of_lintegral (hum.abs.pow_const q).aestronglyMeasurable
    (fun σ => pow_nonneg (abs_nonneg _) q) (by positivity) hbound
  exact ⟨hum.aestronglyMeasurable, h3.1, h3.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
