module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Scale

/-! The step plateau/spread.md, (1): a source next to the plateau is a bounded window
up to a word whose reflected square is the cost of one scale. The mean over translations
replaces the word by a table that splits into two pairings and the deficit form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window two windowed)
open Fourth (form reflect)
open Infrared (scalarLaplace)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Radial (excess)
open Ratio (IsSource box_mono echo)
open Ratio.Trace (slide leg reflected observe_leg)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {w p : Window}

theorem mean_mean_le {r : ℕ} (hw : IsSource w r) {X : Site → Site → ℝ} {e : ℝ}
    (hX : ∀ a ∈ w.support, ∀ b ∈ w.support, X a b ≤ e) :
    ∑ a ∈ w.support, w a * ∑ b ∈ w.support, w b * X a b ≤ e := by
  have h1 {Y : Site → ℝ} (hY : ∀ a ∈ w.support, Y a ≤ e) : ∑ a ∈ w.support, w a * Y a ≤ e := by
    refine (Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (hY a ha) (hw.nonneg a)).trans_eq ?_
    rw [← Finset.sum_mul, source_sum hw, one_mul]
  exact h1 fun a ha => h1 fun b hb => hX a ha b hb

theorem reflected_word (P q : Window) (m : ℤ) :
    reflected i j ν 0 m (leg P * leg q) (leg P * leg q) = echo ν (word i j P q) (.axis 0) m := by
  rw [reflected, echo]
  simp only [map_mul, observe_leg, word]

/-- The reflected square of the mean at one scale. -/
theorem mean_scale (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {A B K : ℝ} {n : ℕ}
    (hG : ∀ k : ℕ, ∀ f g : Window, (∀ x, |f x| ≤ Fourth.cube (2 ^ k) x) →
      (∀ x, |g x| ≤ Fourth.cube (2 ^ k) x) → |Fourth.green i ν f g| ≤ B * 32 ^ k) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hn : 4 ≤ n) {g : Window} (hg : g.support ⊆ box (2 * 2 ^ n))
    (hm : mass g ≤ A * (2 ^ n) ^ 2) (hL : (scalarLaplace g).support ⊆ box (2 * 2 ^ n))
    (hl : mass (scalarLaplace g) ≤ 1 + 125 * A) (hw : IsSource w (2 * 2 ^ n))
    (hs : ∀ x, w x ≤ K / ((2 ^ (n + 4) : ℕ) : ℝ) ^ 3) :
    echo ν (Ratio.Trace.spread w (word i j (scalarLaplace g) (plateau (n + 8)))) (.axis 0)
      (plane n) ≤ (A ^ 2 * (2 * B * 32 ^ 12 + 4099 ^ 6 * (750 / 16)) / 1024 +
        8 * (2050 ^ 6 * (K * (1 + 125 * A)) ^ 2 * 1024 ^ 14 / 16 ^ 6)) * (2 ^ n) ^ 4 *
          cost i j ν 6 (n + 8) := by
  have h1 := form_scale h hij hw.support hK
    (fun x => (abs_of_nonneg (hw.nonneg x)).trans_le (hs x)) hL hl
  have h2 := mean_mean_le hw fun a ha b hb => (le_abs_self _).trans
    (pairings_scale h hij hG hn hg hm (hw.support ha) (hw.support hb))
  rw [echo_spread_word]
  simp only [quad (Current.signed h).2.1 hij, mul_sub, Finset.sum_sub_distrib]
  have h3 (F : Site → Site → ℝ) : ∑ a ∈ w.support, w a * ∑ b ∈ w.support, w b * (8 * F a b) =
      8 * ∑ a ∈ w.support, w a * ∑ b ∈ w.support, w b * F a b := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h3]
  have hE := excess_nonneg h i j (n + 8 - 6)
  have hD := deficit_nonneg (ν := ν) h hij (n + 8 + 6)
  have h4 := neg_le_of_abs_le h1
  set X := A ^ 2 * (2 * B * 32 ^ 12 + 4099 ^ 6 * (750 / 16)) / 1024
  set Y := 2050 ^ 6 * (K * (1 + 125 * A)) ^ 2 * 1024 ^ 14 / 16 ^ 6
  have hX : 0 ≤ X * (2 ^ n) ^ 4 := by positivity
  have hY : 0 ≤ Y * (2 ^ n) ^ 4 := by positivity
  rw [cost]
  nlinarith [mul_nonneg hX hD, mul_nonneg hY hE]

/-- A source of mass one next to the plateau, plateau/spread.md, (1). -/
theorem mixed (h : Threshold.BoundaryState β ν) (_hN : 2 ≤ N.val) (hij : i ≠ j) (hs : Smooth)
    (hw : SpreadHalf ν) : Mixed i j ν := by
  have hr := (Current.signed h).1
  obtain ⟨A, hA, hs⟩ := hs
  obtain ⟨K, hK, hw⟩ := hw 8
  obtain ⟨B, hB, hG⟩ := Fourth.exists_green_bound h (Current.signed h).2.1 i
  set Z := A ^ 2 * (2 * B * 32 ^ 12 + 4099 ^ 6 * (750 / 16)) / 1024 +
    8 * (2050 ^ 6 * (K * (1 + 125 * A)) ^ 2 * 1024 ^ 14 / 16 ^ 6) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  refine ⟨A * 8 ^ 8 + K * Z, 6, 12, by positivity, fun l p hl hp => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ l by omega)
  have hn : 4 ≤ n := by omega
  have hMn : 0 < 2 ^ n := by positivity
  have hM : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hpb : p.support ⊆ box (2 ^ n) := hp.support.trans (box_mono (by
    rw [pow_shift]
    omega))
  obtain ⟨ψ, h1, h2, h3, h4⟩ := hs (2 ^ n) hMn
  push_cast at h3 h4
  have e7 : 2 ^ (n + 8 - 7) = 2 * 2 ^ n := by
    rw [show n + 8 - 7 = n + 1 by omega, pow_succ, mul_comm]
  have e3 : (2:ℤ) ^ (n + 8 - 3) + 1 = plane n + 2 := by
    rw [plane_eq, show n + 8 - 3 = n + 5 by omega, pow_add]
    ring
  set U := blend p (Finsupp.single 0 1 - scalarLaplace ψ)
  have hPU : p - U = scalarLaplace (blend p ψ) := sub_blend p ψ
  have hU : U.support ⊆ box (2 * 2 ^ n) := by
    rw [two_mul]
    exact blend_support hpb h2
  have hUb (x : Site) : |U x| ≤ A / (2 ^ n) ^ 3 := blend_le hp h4 x
  have hgs : (blend p ψ).support ⊆ box (2 * 2 ^ n) := by
    rw [two_mul]
    exact blend_support hpb h1
  have hgm : mass (blend p ψ) ≤ A * (2 ^ n) ^ 2 := (mass_blend_le hp ψ).trans h3
  have hLs : (scalarLaplace (blend p ψ)).support ⊆ box (2 * 2 ^ n) := by
    classical
    rw [← hPU]
    exact Finsupp.support_sub.trans (Finset.union_subset (hpb.trans (box_mono (by omega))) hU)
  have hLm : mass (scalarLaplace (blend p ψ)) ≤ 1 + 125 * A := by
    rw [← hPU]
    refine (mass_sub_le p U).trans (add_le_add ?_ ((mass_le_box hU hUb).trans ?_))
    · rw [mass_eq, Finset.sum_congr rfl fun x _ => abs_of_nonneg (hp.nonneg x), source_sum hp]
    · push_cast
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc _ ≤ (5 * 2 ^ n) ^ 3 * A := by
            gcongr
            linarith
        _ = _ := by ring
  have h8 : (8:ℝ) ^ (n + 8) = 8 ^ 8 * (2 ^ n) ^ 3 := by
    rw [pow_add, mul_comm, show (8:ℝ) = 2 ^ 3 by norm_num, ← pow_mul 2 3 n, mul_comm 3 n,
      pow_mul 2 n 3]
  have h16 : (2 ^ n) ^ 4 ≤ (16:ℝ) ^ (n + 8) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc := cost_nonneg (ν := ν) h hij 6 (n + 8)
  refine ⟨U, by rwa [e7], fun x => (hUb x).trans ?_, ?_⟩
  · rw [h8, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ K * Z * (2 ^ n) ^ 3 := by positivity
    nlinarith
  obtain ⟨w, w1, w2, w3⟩ := hw (2 ^ (n + 4)) (2 * 2 ^ n) (by omega) (by rw [pow_shift]; omega)
    (by rw [pow_shift]; omega)
  have hS : ∀ x ∈ (p - U).support ∪ (plateau (n + 8)).support, 2 * x 0 ≤ (2 ^ (n + 4) : ℕ) := by
    intro x hx
    have hM0 : (0:ℤ) < 2 ^ n := by positivity
    rw [pow_shift]
    push_cast
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [hPU] at hx
      have := box_low hLs x hx
      push_cast at this
      omega
    · have := plateau_low n x hx
      omega
  have h5 := w3 (word i j (p - U) (plateau (n + 8))) _ (continuous_word _ _) (depends_word _ _) hS
  have h6 := mean_scale h hij hG hB.le hK hn hgs hgm hLs hLm w1 w2
  have h7 := echo_antitone (h := (2:ℤ) ^ (n + 8 - 3) + 1) (n := .axis 0)
    (k := 2 * ((2 ^ (n + 4) : ℕ) : ℤ)) hr (continuous_word (i := i) (j := j) (p - U)
      (plateau (n + 8))) (depends_word _ _) (fun x hx => by
        have := hS x hx
        have h9 : (0:ℤ) ≤ ((2 ^ (n + 4) : ℕ) : ℤ) := Int.natCast_nonneg _
        change 2 * x 0 ≤ 2 * ((2 ^ (n + 4) : ℕ) : ℤ)
        linarith) (by rw [e3, plane]; omega)
  rw [reflected_word]
  refine h7.trans (h5.trans ?_)
  rw [hPU]
  refine (mul_le_mul_of_nonneg_left h6 hK).trans ?_
  calc K * (Z * (2 ^ n) ^ 4 * cost i j ν 6 (n + 8)) =
        K * Z * (2 ^ n) ^ 4 * cost i j ν 6 (n + 8) := by ring
    _ ≤ (A * 8 ^ 8 + K * Z) * 16 ^ (n + 8) * cost i j ν 6 (n + 8) := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
