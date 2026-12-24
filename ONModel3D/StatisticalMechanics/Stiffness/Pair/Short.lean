module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Cut
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Mean
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Tail
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Measurable
import Mathlib.Tactic.Linarith

/-! The conditional covariances of the signs which are subtracted in the marked
potential. Their sum over the second site has moments of all orders, uniformly in
the source, so their share in a macroscopic average is of order `R⁻²`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover amplitude kernel covariance covariance_nonneg amplitude_nonneg IsAligned)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Moderate short lift bulk sample
  averaged average_moderate)
open Cut (IsWeight SignDecay cell)
open Local (pairCovariance)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K : Site → SpinConfiguration N → ℝ}

/-- Forgetting the signs is measure preserving onto the law of the environment. -/
theorem preserves_cover (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    MeasurePreserving (cover E) ν.toMeasure (shade E ν).toMeasure :=
  ⟨(Color.continuous_cover E).measurable, rfl⟩

/-- A weight read at the environment has moments of all orders. -/
theorem moderate_weight (hK : IsWeight E ν K) (ht : IsTranslationInvariant ν) (x : Site) :
    Moderate ν.toMeasure (fun q => ∫ η, K 0 η ^ q ∂(shade E ν).toMeasure)
      fun σ => K x (cover E σ) := by
  have hp := preserves_cover E ν
  have h0 (η : SpinConfiguration N) : |K x η| = K x η :=
    abs_of_nonneg (zero_le_one.trans (hK.one_le x η))
  refine ⟨((hK.measurable x).comp hp.measurable).aestronglyMeasurable, fun q => ?_, fun q => ?_⟩
  · simp only [h0]
    exact hp.integrable_comp_of_integrable (hK.integrable_pow ht x q).1
  · simp only [h0]
    rw [← (hK.integrable_pow ht x q).2, Color.integral_shade E ν (G := fun η => K x η ^ q)
      ((hK.measurable x).pow_const q).aestronglyMeasurable]

/-- The sum of the covariances of both colours at one site is bounded by a weight. -/
theorem exists_covariance_weight (hβ : 0 ≤ β) (hs : SignDecay β E ν) :
    ∃ K, IsWeight E ν K ∧ ∀ᵐ η ∂(shade E ν).toMeasure, ∀ (x : Site) (Q : Finset Site),
      ∑ y ∈ Q, pairCovariance β 0 E η x y ≤ 3 * K x η := by
  classical
  refine ⟨Cut.Sign.signWeight β E 0, Cut.Sign.isWeight_signWeight hβ hs 0, ?_⟩
  have hsum : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ x : Site,
      Summable fun y => Twist.weight y ^ (2 * 0) * Cut.Sign.nearby β E x y η :=
    ae_all_iff.mpr fun x => (Cut.Sign.isRapid_nearby hβ hs x).ae_summable (2 * 0)
  filter_upwards [hsum] with η hη x Q
  have h1 := Cut.Sign.sum_le_signWeight hβ (r := 0) (hη x) (B := Q.erase x) (by
    refine Finset.disjoint_left.mpr fun y hy hc => (Finset.mem_erase.mp hy).1 ?_
    funext i
    have := Cut.mem_cell.mp hc i
    simp only [Nat.cast_zero, abs_nonpos_iff] at this
    omega)
  have hn (u v : Site) : 0 ≤ pairCovariance β 0 E η u v := Local.pairCovariance_nonneg hβ E η u v
  have h2 : ∑ y ∈ Q.erase x, pairCovariance β 0 E η x y ≤ Cut.Sign.signWeight β E 0 x η := by
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (h1.trans_eq (by simp))
    rw [Cut.Sign.pairCovariance_comm]
    exact Finset.single_le_sum (f := fun u => pairCovariance β 0 E η y u) (fun u _ => hn y u)
      (Cut.self_mem_cell x 1)
  have h3 := (Cut.Sign.isWeight_signWeight hβ hs 0).one_le x η
  have h4 : ∑ y ∈ Q, pairCovariance β 0 E η x y ≤
      pairCovariance β 0 E η x x + ∑ y ∈ Q.erase x, pairCovariance β 0 E η x y := by
    by_cases hx : x ∈ Q
    · rw [Finset.add_sum_erase Q _ hx]
    · rw [Finset.erase_eq_of_notMem hx]
      exact le_add_of_nonneg_left (hn x x)
  linarith [Cut.Sign.pairCovariance_le (E := E) hβ η x x]

/-- The subtracted part of the kernel applied to a source. -/
def gap (β : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site) (σ : SpinConfiguration N) :
    ℝ := ∑ y ∈ Q, short β E x y σ * g y

theorem measurable_gap (hβ : 0 ≤ β) (Q : Finset Site) (g : Site → ℝ) (x : Site) :
    Measurable (gap β E Q g x) :=
  Finset.measurable_fun_sum _ fun y _ => (((Cut.measurable_amplitude E.p x).mul
    (Cut.measurable_amplitude E.p y)).mul (Compact.measurable_covariance hβ x y)).mul_const _

/-- The subtracted part has moments of all orders, uniformly in the source. -/
theorem exists_gap (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (hs : SignDecay β E ν) :
    ∃ m : ℕ → ℝ, ∀ Q g, (∀ x, |g x| ≤ 1) → ∀ x, Moderate ν.toMeasure m (gap β E Q g x) := by
  obtain ⟨K, hK, hc⟩ := exists_covariance_weight hβ hs
  have h3 : Moderate ν.toMeasure (fun q => (3:ℝ) ^ q) fun _ : SpinConfiguration N => (3:ℝ) :=
    Moderate.of_bound aestronglyMeasurable_const (ae_of_all _ fun _ => by norm_num)
  refine ⟨_, fun Q g hg x => (h3.mul (moderate_weight hK ht x)).of_le
    (measurable_gap hβ Q g x).aestronglyMeasurable ?_⟩
  filter_upwards [Compact.ae_cover hc] with σ hσ
  have h1 := hσ x Q
  simp only [Cut.Sign.pairCovariance_cover] at h1
  refine le_trans ?_ (h1.trans (le_abs_self _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hg y)).trans ((Compact.abs_short_le x y σ).trans ?_)
  rw [abs_of_nonneg (covariance_nonneg hβ le_rfl (amplitude_nonneg _ _) x y)]
  exact Color.covariance_le_pair hβ E σ x y

/-- The pairing of two sources through the kernel is a spatial average of the
potential with the height, and a small average of the subtracted part. -/
theorem pairing_eq (hβ : 0 ≤ β) {M' R : ℕ} (hR : 1 ≤ R) (Q : Finset Site) (f : RealTest) (g : Site → ℝ)
    (σ : SpinConfiguration N) : Decouple.pairing β E R (box (M' * R)) Q (sample R f) g σ =
      Compact.average M' R f (fun x => lift β E x σ * bulk β E R Q g x σ) +
        Compact.average M' R f (fun x => gap β E Q g x σ) / (R:ℝ) ^ 2 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have h1 (x : Site) : lift β E x σ * bulk β E R Q g x σ =
      (∑ y ∈ Q, Strip.excess β (amplitude E.p σ) x y * g y) / (R:ℝ) ^ 2 :=
    Strip.height_mul_bulk hβ E R Q g x σ
  simp only [Compact.average, h1]
  rw [Decouple.pairing, div_div, ← pow_add, div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  have h2 : ∑ x ∈ box (M' * R), ∑ y ∈ Q, sample R f x * g y * kernel β 0 (amplitude E.p σ) x y =
      (∑ x ∈ box (M' * R), sample R f x * ((∑ y ∈ Q, Strip.excess β (amplitude E.p σ) x y * g y) /
        (R:ℝ) ^ 2)) * (R:ℝ) ^ 2 + ∑ x ∈ box (M' * R), sample R f x * gap β E Q g x σ := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_add, gap, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Strip.excess, short]
    ring
  rw [h2]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
