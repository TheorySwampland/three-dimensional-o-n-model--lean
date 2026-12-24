module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Trace
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Creep
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Fiber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness

/-! A random array takes nearly the same values at the representatives of a site
and of a bond near it. The mean square of the difference, with a random weight
with bounded moments, is at most the power 63/100 of the energy density,
continuity/variable.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Stiffness.Compact (Moderate Nearby twice moved)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℝ≥0∞} {r : ℕ}
  {c : LatticeBond → Ω → ℝ} {D : Site → Ω → ℝ} {p : LatticeBond → Ω → Site}
  {π : Ω → Site → Site} {b B : ℝ}

/-- The moments at the representative of a bond. -/
theorem Posts.moderate (h : Posts μ K r c D p π) {m : ℕ → ℝ} {U : Site → Ω → ℝ}
    (hU : ∀ x, Moderate μ m (U x)) (e : LatticeBond) :
    Moderate μ (twice m) fun ω => U (p e ω) ω := by
  classical
  have h1 : (fun ω => U (p e ω) ω) =
      {ω | p e ω = e.1}.piecewise (U e.1) (U (target e)) := by
    funext ω
    by_cases hω : p e ω = e.1
    · rw [Set.piecewise_eq_of_mem _ _ _ hω, hω]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω, (h.member e ω).resolve_left hω]
  have hs : Moderate μ (twice m) fun ω => |U e.1 ω| + |U (target e) ω| :=
    (hU e.1).abs.add (hU (target e)).abs
  refine hs.of_le ?_ (.of_forall fun ω => ?_)
  · rw [h1]
    exact .piecewise (h.reading e).nullMeasurableSet (hU e.1).measurable.restrict
      (hU (target e)).measurable.restrict
  · rw [abs_of_nonneg (by positivity : 0 ≤ |U e.1 ω| + |U (target e) ω|)]
    rcases h.member e ω with he | he <;> rw [he]
    · linarith [abs_nonneg (U (target e) ω)]
    · linarith [abs_nonneg (U e.1 ω)]

theorem mul_le_squares (x y : ℝ≥0∞) : x * y ≤ x ^ (2:ℝ) + y ^ (2:ℝ) := by
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  rcases le_total x y with h | h
  · exact (mul_le_mul_left h y).trans_eq (sq y).symm |>.trans le_add_self
  · exact (mul_le_mul_right h x).trans_eq (sq x).symm |>.trans le_self_add

/-- The jumps along the path of one displacement. -/
theorem sum_toil_le {H : Site → Ω → ℝ≥0∞} (hH : ∀ x, AEMeasurable (H x) μ) {q : ℝ} (hq : 1 ≤ q)
    {A N : ℝ≥0∞} (h : ∀ S : Finset Site, S.card ≤ N → ∑ x ∈ S, ∫⁻ ω, H x ω ^ q ∂μ ≤ A)
    {S : Finset Site} (hS : S.card ≤ N) (z : Site) :
    ∑ x ∈ S, ∫⁻ ω, toil (fun x => H x ω) x z ^ q ∂μ ≤ ((size z + 1 : ℕ) : ℝ≥0∞) ^ q * A := by
  have hm (x : Site) (j : ℕ) : AEMeasurable (fun ω => H (x + creep z j) ω ^ q) μ :=
    (hH _).pow_const _
  have hc : ((size z + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have h1 (x : Site) : ∫⁻ ω, toil (fun x => H x ω) x z ^ q ∂μ ≤ ((size z + 1 : ℕ) : ℝ≥0∞) ^ (q - 1) *
      ∑ j ∈ Finset.range (size z + 1), ∫⁻ ω, H (x + creep z j) ω ^ q ∂μ := by
    rw [← lintegral_finsetSum' _ fun j _ => hm x j, ← lintegral_const_mul'' _
      (Finset.aemeasurable_fun_sum _ fun j _ => hm x j)]
    refine lintegral_mono fun ω => ?_
    have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.range (size z + 1))
      (fun j => H (x + creep z j) ω) hq
    rwa [Finset.card_range] at this
  have h2 (j : ℕ) : ∑ x ∈ S, ∫⁻ ω, H (x + creep z j) ω ^ q ∂μ ≤ A := by
    have := h (S.map (addRightEmbedding (creep z j))) (by rwa [Finset.card_map])
    rwa [Finset.sum_map] at this
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => h2 j) _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1
  nth_rw 2 [← ENNReal.rpow_one ((size z + 1 : ℕ) : ℝ≥0∞)]
  rw [← ENNReal.rpow_add _ _ hc (ENNReal.natCast_ne_top _), sub_add_cancel]

/-- The number of steps is paid by the stretched exponential. -/
theorem size_rpow_le (z : Site) {a : ℝ} (ha' : a ≤ 2) :
    ((size z + 1 : ℕ) : ℝ≥0∞) ^ a ≤ ENNReal.ofReal (1 + ‖z‖) ^ 2 := by
  have h1 : ((size z + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ‖z‖) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [size_le z]
  have h2 : (1:ℝ≥0∞) ≤ ((size z + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos _
  refine (ENNReal.rpow_le_rpow_of_exponent_le h2 ha').trans ?_
  rw [ENNReal.rpow_two]
  exact pow_le_pow_left' h1 2

variable [IsProbabilityMeasure μ]

/-- continuity/variable.md (4). The constant does not depend on the array, on the
region or on the energy density ξ. -/
theorem Posts.exists_replace (h : Posts μ K r c D p π) (hπ : Nearby μ b B π) (m m' : ℕ → ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ U : Site → Ω → ℝ, (∀ x, Moderate μ m (U x)) →
      ∀ T : Site → Ω → ℝ, (∀ x, Moderate μ m' (T x)) → ∀ N ξ : ℝ≥0∞,
        ∫⁻ ω, ∑' e, rise c (fun x => U x ω) e ω ∂μ ≤ N * ξ → ∀ S : Finset Site, S.card ≤ N →
          ∀ a : Site → LatticeBond, (∀ x, a x ∈ Span.near x) →
            ∑ x ∈ S, ∫⁻ ω, ‖T x ω‖ₑ * ‖U (p (a x) ω) ω - U (π ω x) ω‖ₑ ^ (2:ℝ) ∂μ ≤
              N * (C * ξ ^ (63/100 : ℝ)) := by
  obtain ⟨C₁, hC₁, hJ⟩ := h.exists_jump (q := 32/25) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂⟩ := exists_pow_mul_thin (c := b / 128) (by linarith [hπ.rate]) 2
  let mG (q : ℕ) : ℝ := 2 ^ q * (twice m q + moved b B m q)
  let C₃ : ℝ≥0∞ := ENNReal.ofReal √B * (2 * (ENNReal.ofReal (1 + m' ⌈(256:ℝ)⌉₊) +
    ENNReal.ofReal (1 + mG ⌈(37/50 * 256 : ℝ)⌉₊))) ^ (1/2 : ℝ)
  have hC₃ : C₃ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness))
  refine ⟨(K * 2) ^ (63/50 : ℝ) * (C₁ ^ (63/64 : ℝ) * C₃ ^ (1/64 : ℝ)) *
    (C₂ * ∑' z, thin (b / 128 / 2) z), ?_, fun U hU T hT N ξ hE S hS a ha => ?_⟩
  · have := (tsum_thin_lt_top (c := b / 128 / 2) (by linarith [hπ.rate])).ne
    have hK : (K * 2) ^ (63/50 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top h.finite (by simp))
    have h1 := ENNReal.rpow_ne_top_of_nonneg (y := (63/64 : ℝ)) (by norm_num) hC₁
    have h2 := ENNReal.rpow_ne_top_of_nonneg (y := (1/64 : ℝ)) (by norm_num) hC₃
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (ENNReal.mul_ne_top h1 h2))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top this)
  have hUm (x : Site) : AEMeasurable (U x) μ := (hU x).measurable.aemeasurable
  let G (x : Site) (ω : Ω) : ℝ := U (p (a x) ω) ω - U (π ω x) ω
  have hG (x : Site) : Moderate μ mG (G x) := (h.moderate hU (a x)).sub (hπ.moderate hU x)
  let Y (x : Site) (ω : Ω) : ℝ≥0∞ := (‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (37/50 : ℝ)) ^ (64:ℝ)
  have hTm (x : Site) : AEMeasurable (fun ω => ‖T x ω‖ₑ) μ := (hT x).measurable.aemeasurable.eNorm
  have hGm (x : Site) : AEMeasurable (fun ω => ‖G x ω‖ₑ) μ := (hG x).measurable.aemeasurable.eNorm
  have hYm (x : Site) : AEMeasurable (Y x) μ := ((hTm x).mul ((hGm x).pow_const _)).pow_const _
  have hY (x : Site) : ∫⁻ ω, Y x ω ^ (2:ℝ) ∂μ ≤ 2 * (ENNReal.ofReal (1 + m' ⌈(256:ℝ)⌉₊) +
      ENNReal.ofReal (1 + mG ⌈(37/50 * 256 : ℝ)⌉₊)) := by
    have h1 (ω : Ω) : Y x ω ^ (2:ℝ) ≤ ‖T x ω‖ₑ ^ (256:ℝ) + ‖G x ω‖ₑ ^ (37/50 * 256 : ℝ) := by
      have := mul_le_squares (‖T x ω‖ₑ ^ (128:ℝ)) (‖G x ω‖ₑ ^ (37/50 * 128 : ℝ))
      simp only [Y]
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at this
      convert this using 3 <;> norm_num
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left' ((hTm x).pow_const _), two_mul]
    exact (add_le_add (lintegral_rpow_le (hT x) (by norm_num))
      (lintegral_rpow_le (hG x) (by norm_num))).trans le_self_add
  let H (x : Site) (ω : Ω) : ℝ≥0∞ := jump r c D (fun x => U x ω) x ω
  have hHm (x : Site) : AEMeasurable (H x) μ := h.aemeasurable_jump hUm x
  let A (x z : Site) : Set Ω := {ω | π ω x = x + z}
  -- one displacement
  have key (z : Site) : ∑ x ∈ S, ∫⁻ ω, (A x z).indicator
      (fun ω => ‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (2:ℝ)) ω ∂μ ≤
        N * ((K * 2) ^ (63/50 : ℝ) * (C₁ ^ (63/64 : ℝ) * C₃ ^ (1/64 : ℝ)) * ξ ^ (63/100 : ℝ)) *
          (C₂ * thin (b / 128 / 2) z) := by
    have h1 (x : Site) : ∀ᵐ ω ∂μ, (A x z).indicator (fun ω => ‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (2:ℝ)) ω ≤
        (K * 2) ^ (63/50 : ℝ) * ((toil (fun x => H x ω) x z ^ (32/25 : ℝ)) ^ (63/64 : ℝ) *
          (A x z).indicator (Y x) ω ^ (1/64 : ℝ)) := by
      filter_upwards [h.bond, h.site] with ω h2 h3
      by_cases hω : ω ∈ A x z
      · have h4 : π ω x = x + z := hω
        have h5 := reach_le (v := fun e => U (p e ω) ω) (H := fun i => K * H i ω)
          (w := U (π ω x) ω) (x := x) (z := z) (h2 fun x => U x ω)
          (by rw [← h4]; exact h3 (fun x => U x ω) x) (ha x)
        have h6 : toil (fun i => K * H i ω) x z = K * toil (fun x => H x ω) x z := by
          rw [toil, toil, Finset.mul_sum]
        rw [h6, mul_left_comm, ← mul_assoc] at h5
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        simp only [Y]
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← mul_assoc]
        norm_num only [ENNReal.rpow_one]
        have h7 := ENNReal.rpow_le_rpow h5 (by norm_num : (0:ℝ) ≤ 63/50)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h7
        calc ‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (2:ℝ) =
            ‖G x ω‖ₑ ^ (63/50 : ℝ) * (‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (37/50 : ℝ)) := by
              rw [mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
              norm_num
          _ ≤ _ := mul_le_mul_left h7 _
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    have hi (x : Site) : AEMeasurable (fun ω => (A x z).indicator (Y x) ω) μ :=
      (hYm x).indicator (hπ.measurable x _)
    have ht (x : Site) : AEMeasurable (fun ω => toil (fun x => H x ω) x z ^ (32/25 : ℝ)) μ :=
      (Finset.aemeasurable_fun_sum _ fun j _ => hHm _).pow_const _
    have h2 : ∑ x ∈ S, ∫⁻ ω, toil (fun x => H x ω) x z ^ (32/25 : ℝ) ∂μ ≤
        N * (((size z + 1 : ℕ) : ℝ≥0∞) ^ (32/25 : ℝ) * (C₁ * ξ ^ (32/25 / 2 : ℝ))) :=
      (sum_toil_le hHm (by norm_num) (hJ U hUm N ξ hE) hS z).trans_eq (mul_left_comm _ _ _)
    have h3 : ∑ x ∈ S, ∫⁻ ω, (A x z).indicator (Y x) ω ∂μ ≤ N * (C₃ * thin (b / 2) z) := by
      refine (Finset.sum_le_sum fun x _ => lintegral_shift_le hπ x z (hYm x) (hY x)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left hS _
    calc _ ≤ ∑ x ∈ S, ∫⁻ ω, (K * 2) ^ (63/50 : ℝ) *
            ((toil (fun x => H x ω) x z ^ (32/25 : ℝ)) ^ (63/64 : ℝ) *
              (A x z).indicator (Y x) ω ^ (1/64 : ℝ)) ∂μ :=
          Finset.sum_le_sum fun x _ => lintegral_mono_ae (h1 x)
      _ = (K * 2) ^ (63/50 : ℝ) * ∑ x ∈ S, ∫⁻ ω,
            (toil (fun x => H x ω) x z ^ (32/25 : ℝ)) ^ (63/64 : ℝ) *
              (A x z).indicator (Y x) ω ^ (1/64 : ℝ) ∂μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ =>
            lintegral_const_mul'' _ (((ht x).pow_const _).mul ((hi x).pow_const _))
      _ ≤ (K * 2) ^ (63/50 : ℝ) *
            ((N * (((size z + 1 : ℕ) : ℝ≥0∞) ^ (32/25 : ℝ) * (C₁ * ξ ^ (32/25 / 2 : ℝ)))) ^ (63/64 : ℝ) *
              (N * (C₃ * thin (b / 2) z)) ^ (1/64 : ℝ)) :=
          mul_le_mul_right ((sum_lintegral_split S (fun x _ => ht x) (fun x _ => hi x) (by norm_num)
            (by norm_num) (by norm_num)).trans (mul_le_mul' (ENNReal.rpow_le_rpow h2 (by norm_num))
              (ENNReal.rpow_le_rpow h3 (by norm_num)))) _
      _ = N * ((K * 2) ^ (63/50 : ℝ) * (C₁ ^ (63/64 : ℝ) * C₃ ^ (1/64 : ℝ)) * ξ ^ (63/100 : ℝ)) *
            (((size z + 1 : ℕ) : ℝ≥0∞) ^ (63/50 : ℝ) * thin (b / 128) z) := by
          generalize (K * 2) ^ (63/50 : ℝ) = k
          rw [split_volume (by norm_num) (by norm_num) (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            thin_rpow _ _ (by norm_num)]
          have e1 : (32/25 * (63/64) : ℝ) = 63/50 := by norm_num
          have e2 : (32/25 / 2 * (63/64) : ℝ) = 63/100 := by norm_num
          have e3 : 1/64 * (b / 2) = b / 128 := by ring
          rw [e1, e2, e3]
          ring
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          exact (mul_le_mul_left (size_rpow_le z (by norm_num)) _).trans (hC₂ z)
  have hF (x : Site) : AEMeasurable (fun ω => ‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (2:ℝ)) μ :=
    (hTm x).mul ((hGm x).pow_const _)
  calc ∑ x ∈ S, ∫⁻ ω, ‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (2:ℝ) ∂μ
      = ∑' z, ∑ x ∈ S, ∫⁻ ω, (A x z).indicator (fun ω => ‖T x ω‖ₑ * ‖G x ω‖ₑ ^ (2:ℝ)) ω ∂μ := by
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        exact Finset.sum_congr rfl fun x _ => lintegral_fiber hπ.measurable x (hF x)
    _ ≤ ∑' z, N * ((K * 2) ^ (63/50 : ℝ) * (C₁ ^ (63/64 : ℝ) * C₃ ^ (1/64 : ℝ)) *
          ξ ^ (63/100 : ℝ)) * (C₂ * thin (b / 128 / 2) z) := tsum_le_tsum key
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
