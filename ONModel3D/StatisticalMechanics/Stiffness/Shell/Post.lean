module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Window
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Split
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Random representatives of the bonds, and the jumps of a random array between
the representatives of bonds near a site. A power below 9/7 of the jumps has a
mean controlled by the energy, since the weights have all moments below 9/5,
continuity/variable.md (3) and (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The sum of an array of bonds over the window of radius r around a site. -/
def window (r : ℕ) (a : LatticeBond → ℝ≥0∞) (i : Site) : ℝ≥0∞ := ∑ e ∈ bondsIn (move i (box r)), a e

/-- The energy of a function at a bond. -/
def rise (c : LatticeBond → Ω → ℝ) (u : Site → ℝ) (e : LatticeBond) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (c e ω * (u (target e) - u e.1) ^ 2)

/-- The root of the weight of a site times the energy in its window. -/
def jump (r : ℕ) (c : LatticeBond → Ω → ℝ) (D : Site → Ω → ℝ) (u : Site → ℝ) (i : Site)
    (ω : Ω) : ℝ≥0∞ :=
  (ENNReal.ofReal (D i ω) * window r (fun e => rise c u e ω) i) ^ (1/2 : ℝ)

theorem window_count (r : ℕ) (S : Finset Site) (y : Site) :
    ({i ∈ S | y ∈ move i (box r)}).card ≤ (box r).card := by
  refine Finset.card_le_card_of_injOn (fun i => y - i) (fun i hi => ?_)
    fun i _ j _ h => sub_right_injective h
  have h := (Finset.mem_filter.mp hi).2
  rwa [← add_sub_cancel i y, mem_move] at h

/-- Every bond lies in a bounded number of windows. -/
theorem sum_window_le (r : ℕ) (a : LatticeBond → ℝ≥0∞) (S : Finset Site) :
    ∑ i ∈ S, window r a i ≤ (box r).card * ∑' e, a e := by
  have h1 (i : Site) : window r a i ≤ ∑' e : LatticeBond, if e.1 ∈ move i (box r) then a e else 0 := by
    refine le_trans (Finset.sum_le_sum fun e he => ?_) (_root_.sum_le_tsum _)
    rw [ite_eq_left (mem_bondsIn.mp he).1]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Summable.tsum_finsetSum fun i _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast window_count r S e.1) _

/-- Random representatives p of the bonds with weights D of the sites, and
representatives π of the sites where a bond representative is within one jump. -/
structure Posts (μ : Measure Ω) (K : ℝ≥0∞) (r : ℕ) (c : LatticeBond → Ω → ℝ) (D : Site → Ω → ℝ)
    (p : LatticeBond → Ω → Site) (π : Ω → Site → Site) : Prop where
  finite : K ≠ ⊤
  member : ∀ e ω, p e ω = e.1 ∨ p e ω = target e
  reading : ∀ e, MeasurableSet {ω | p e ω = e.1}
  cost : ∀ i, Measurable (D i)
  conductance : ∀ e, Measurable (c e)
  one_le : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ D i ω
  moment : ∀ q : ℝ, 0 < q → q < 9/5 → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i,
    ∫⁻ ω, ENNReal.ofReal (D i ω) ^ q ∂μ ≤ C
  bond : ∀ᵐ ω ∂μ, ∀ (u : Site → ℝ) (i : Site), ∀ e ∈ Span.near i, ∀ f ∈ Span.near i,
    ‖u (p e ω) - u (p f ω)‖ₑ ≤ K * jump r c D u i ω
  site : ∀ᵐ ω ∂μ, ∀ (u : Site → ℝ) (x : Site), ∀ e ∈ Span.near (π ω x),
    ‖u (p e ω) - u (π ω x)‖ₑ ≤ K * jump r c D u (π ω x) ω

namespace Posts

variable {K : ℝ≥0∞} {r : ℕ} {c : LatticeBond → Ω → ℝ} {D : Site → Ω → ℝ}
  {p : LatticeBond → Ω → Site} {π : Ω → Site → Site} {U : Site → Ω → ℝ}

theorem aemeasurable_rise (h : Posts μ K r c D p π) (hU : ∀ x, AEMeasurable (U x) μ)
    (e : LatticeBond) : AEMeasurable (fun ω => rise c (fun x => U x ω) e ω) μ :=
  ((h.conductance e).aemeasurable.mul (((hU _).sub (hU _)).pow_const 2)).ennreal_ofReal

theorem aemeasurable_window (h : Posts μ K r c D p π) (hU : ∀ x, AEMeasurable (U x) μ) (i : Site) :
    AEMeasurable (fun ω => window r (fun e => rise c (fun x => U x ω) e ω) i) μ :=
  Finset.aemeasurable_fun_sum _ fun e _ => h.aemeasurable_rise hU e

theorem aemeasurable_jump (h : Posts μ K r c D p π) (hU : ∀ x, AEMeasurable (U x) μ) (i : Site) :
    AEMeasurable (fun ω => jump r c D (fun x => U x ω) i ω) μ :=
  ((h.cost i).ennreal_ofReal.aemeasurable.mul (h.aemeasurable_window hU i)).pow_const _

/-- The energies of all windows. -/
theorem sum_window (h : Posts μ K r c D p π) (hU : ∀ x, AEMeasurable (U x) μ) {A : ℝ≥0∞}
    (hE : ∫⁻ ω, ∑' e, rise c (fun x => U x ω) e ω ∂μ ≤ A) (S : Finset Site) :
    ∑ i ∈ S, ∫⁻ ω, window r (fun e => rise c (fun x => U x ω) e ω) i ∂μ ≤ (box r).card * A := by
  rw [← lintegral_finsetSum' _ fun i _ => h.aemeasurable_window hU i]
  refine (lintegral_mono fun ω => sum_window_le r _ S).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact mul_le_mul_right hE _

/-- The jumps in the mean of an order below 9/7. -/
theorem exists_jump (h : Posts μ K r c D p π) {q : ℝ} (hq : 0 < q) (hq' : q < 9/7) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ U : Site → Ω → ℝ, (∀ x, AEMeasurable (U x) μ) → ∀ N ξ : ℝ≥0∞,
      ∫⁻ ω, ∑' e, rise c (fun x => U x ω) e ω ∂μ ≤ N * ξ → ∀ S : Finset Site, S.card ≤ N →
        ∑ i ∈ S, ∫⁻ ω, jump r c D (fun x => U x ω) i ω ^ q ∂μ ≤ N * (C * ξ ^ (q / 2)) := by
  have h2 : 0 < 2 - q := by linarith
  have hs : q / (2 - q) < 9/5 := by
    rw [div_lt_iff₀ h2]
    linarith
  obtain ⟨M, hM, hD⟩ := h.moment (q / (2 - q)) (div_pos hq h2) hs
  have ha : 0 ≤ q / 2 := by positivity
  have hb : 0 ≤ 1 - q / 2 := by linarith
  refine ⟨((box r).card : ℝ≥0∞) ^ (q / 2) * M ^ (1 - q / 2), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha (ENNReal.natCast_ne_top _))
    (ENNReal.rpow_ne_top_of_nonneg hb hM), fun U hU N ξ hE S hS => ?_⟩
  have he (i : Site) (ω : Ω) : jump r c D (fun x => U x ω) i ω ^ q =
      window r (fun e => rise c (fun x => U x ω) e ω) i ^ (q / 2) *
        (ENNReal.ofReal (D i ω) ^ (q / (2 - q))) ^ (1 - q / 2) := by
    rw [jump, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_comm]
    congr 2 <;> field_simp
  simp only [he]
  refine (sum_lintegral_split S (fun i _ => h.aemeasurable_window hU i)
    (fun i _ => (h.cost i).ennreal_ofReal.aemeasurable.pow_const _) ha hb (add_sub_cancel _ _)).trans ?_
  have h3 := h.sum_window hU hE S
  rw [mul_left_comm] at h3
  have h4 : ∑ i ∈ S, ∫⁻ ω, ENNReal.ofReal (D i ω) ^ (q / (2 - q)) ∂μ ≤ N * M := by
    refine (Finset.sum_le_sum fun i _ => hD i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left hS _
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h3 ha) (ENNReal.rpow_le_rpow h4 hb)).trans (le_of_eq ?_)
  rw [split_volume ha hb (add_sub_cancel _ _), ENNReal.mul_rpow_of_nonneg _ _ ha]
  ring

end Posts

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
