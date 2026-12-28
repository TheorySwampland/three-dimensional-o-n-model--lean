module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Gap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! A single finite box with small charge gap selects two terminal
points. The points are chosen before the subset of the inner annulus.
Neither a limiting field nor convergence of the entire sequence of
cumulants is assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter MeasureTheory NonGaussian Threshold
open Critical (slidingConstant slidingConstant_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Long.Profile (deficitAt)
open Long.Outward (terminal ringSites terminal_card terminal_box density_multiple
  volumeFactor volume_upper)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L N : ℕ} {δ ε : ℝ}

/-- Prescribe the offset and the enlargement of the deficit window
first. A single later gap then bounds the normalized quadruple sum. -/
theorem window (hν : IsFreeBoundaryState betaChi ν) (a k : ℕ) (hk : 0 < k)
    (he : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ d : ℕ, ∀ i : ℕ, Charge.gap ν (2^(i+d)) < κ →
      deficitAt ν k (i+a) < ε := by
  obtain ⟨q, hq, ht⟩ := ((eventually_ge_atTop (a+k)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he))).exists
  obtain ⟨d, κ, hκ, h⟩ := Segment.gap q
  rw [StatisticalMechanics.free_unique hν free_at_chi]
  refine ⟨κ, hκ, d, ?_⟩
  intro i hi
  have hu := h i a (k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hk] at hu
  exact (lt_of_not_ge (fun h' => hi.not_ge (hu h'))).trans ht

theorem deficit_pair_all (hν : IsFreeBoundaryState betaChi ν)
    (hL : 0 < L) (hN : 0 < N) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ d : ℕ, ∀ i : ℕ, Charge.gap ν (2^(i+d)) < κ →
      let R : ℕ := 2^i
      ∃ x ∈ terminal L R (N*R), ∃ y ∈ terminal L R (N*R),
        ∀ E ⊆ ringSites L R, δ * (R : ℝ)^3 ≤ E.card →
          (∑ z ∈ E, Bridge.deficit ν 0 z x y) ≤ ε * E.card * boxDensity ν (N*R)^2 := by
  obtain ⟨a,ha⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually_ge_atTop
    (N+L+1)).exists
  let J : ℕ := 2^a
  have hj : 0 < J := by unfold J; positivity
  have hsize : N+L+1 ≤ J := ha
  have hn (o z x y : Site) : 0 ≤ Bridge.deficit ν o z x y := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact Bridge.deficit_nonneg betaChi_pos.le o z x y
  have hp := slidingConstant_pos
  have hv : 0 < volumeFactor L := by unfold volumeFactor; positivity
  let e := ε * δ / (volumeFactor L * slidingConstant^2)
  have hep : 0 < e := by unfold e; positivity
  let b := 1/(J : ℝ)^3
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨κ,hκ,d,hshift⟩ := window hν a 3 (by decide)
    (by positivity : 0 < b * (b * (e * (b / ((2:ℝ)^0)^3))))
  refine ⟨κ,hκ,d,?_⟩
  intro i hi R
  have hr : 0 < R := by unfold R; positivity
  have hh := hshift i hi
  rw [deficitAt, Long.Margin.quad, show 2^(i+a) = J*R by unfold J R; rw [pow_add,mul_comm]] at hh
  have sub : box (L*R) ⊆ box (2*(J*R)) := by
    intro u hu'
    rw [Critical.mem_box_norm] at hu' ⊢
    have hle : L*R ≤ J*R := Nat.mul_le_mul_right _ (by omega)
    exact hu'.trans (Nat.cast_le.mpr (by omega))
  have sub' : terminal L R (N*R) ⊆ box (2*(J*R)) := by
    intro u hu'
    have hle : N*R+L*R+R ≤ J*R := by
      simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right R hsize
    exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp
      (terminal_box L R (N*R) hu')).trans (Nat.cast_le.mpr (by omega)))
  have heq : 1/(J:ℝ)^3 * (↑(J*R:ℕ):ℝ)^3 = (R:ℝ)^3 := by
    rw [Nat.cast_mul,mul_pow]
    field_simp
  obtain ⟨x,hx,y,hy,h⟩ := Average.pair_small hn (Average.deficit_shift hν)
    (boxSum_pos hν (J*R)) hb hb hep (M := 0) hh (Nat.mul_pos hj hr) le_rfl
    (by simp) sub sub' (by
      rw [show b = 1/(J:ℝ)^3 from rfl,heq,box_card]
      exact_mod_cast Nat.pow_le_pow_left (by have := Nat.le_mul_of_pos_left R hL; omega) 3)
    (by rw [show b = 1/(J:ℝ)^3 from rfl,heq,terminal_card,← Nat.cast_pow])
  refine ⟨x,hx,y,hy,fun E hE he' => ?_⟩
  have hle : E ⊆ box (L*R) := fun _ hz => (Finset.mem_filter.mp (hE hz)).1
  have hden := density_multiple hν (Nat.mul_pos hN hr)
    (Nat.mul_le_mul_right R (show N ≤ J by omega))
  have hg := boxDensity_pos hν (Nat.mul_pos hj hr)
  have hm := boxDensity_pos hν (Nat.mul_pos hN hr)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ => hn ..)).trans (h.trans ?_)
  change e * ((box (L*R)).card:ℝ) * boxDensity ν (J*R)^2 ≤ _
  calc
    _ ≤ e * (volumeFactor L * (R:ℝ)^3) * (slidingConstant * boxDensity ν (N*R))^2 := by
      gcongr
      exact volume_upper L hr
    _ = ε * (δ * (R:ℝ)^3) * boxDensity ν (N*R)^2 := by unfold e; field_simp
    _ ≤ _ := by gcongr

/-- The outer pair is selected at a single sufficiently quiet scale. -/
theorem deficit_pair (hν : IsFreeBoundaryState betaChi ν)
    (hL : 0 < L) (hN : 0 < N) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ d : ℕ, ∀ᶠ i : ℕ in atTop, Charge.gap ν (2^(i+d)) < κ →
      let R : ℕ := 2^i
      ∃ x ∈ terminal L R (N*R), ∃ y ∈ terminal L R (N*R),
        ∀ E ⊆ ringSites L R, δ * (R : ℝ)^3 ≤ E.card →
          (∑ z ∈ E, Bridge.deficit ν 0 z x y) ≤ ε * E.card * boxDensity ν (N*R)^2 := by
  obtain ⟨κ,hκ,d,h⟩ := deficit_pair_all hν hL hN hδ he
  exact ⟨κ,hκ,d,Eventually.of_forall h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
