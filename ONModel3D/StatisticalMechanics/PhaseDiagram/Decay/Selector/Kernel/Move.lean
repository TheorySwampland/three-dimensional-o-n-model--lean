module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Continuous
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Result

/-! Uniform continuity of the double-label word near an axial pair. Translate the
first lattice site to the chosen corner and shift the other by the remaining offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Chain
open Tensor (point corner)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {p q : Space} {a : Fin 3} {R : ℕ}

theorem corner_error (R : ℕ) (p : Space) (l : Fin 3) :
    |(corner R p l : ℝ) - R * p l| ≤ 1 := by
  have h1 : (corner R p l : ℝ) ≤ R * p l := Int.floor_le _
  have h2 : R * p l < (corner R p l : ℝ) + 1 := Int.lt_floor_add_one _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem one_pole (R : ℕ) {ρ D : ℝ} (hρ : 1 ≤ ρ * R) (hs : ρ ≤ D / 2) (hD : 0 ≤ D)
    (hp : ∀ l, |p l| ≤ D / 2) (s : Bool) :
    Spread 1 D 1 R [.pole s (corner R p)] ∧ Close R ρ p [.pole s (corner R p)] := by
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  constructor
  · refine ⟨?_, by simp⟩
    intro d hd
    rw [List.mem_singleton.mp hd]
    refine ⟨le_rfl, fun x hx => ?_⟩
    rw [mem_singleton.mp hx]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
    rw [Int.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right (hp l) h0
    have h2 := mul_le_mul_of_nonneg_right hs h0
    have h3 := abs_le.mp (corner_error R p l)
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self (p l)) h0
    have h5 := mul_le_mul_of_nonneg_left (neg_le_abs (p l)) h0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro d hd x hx l
    rw [List.mem_singleton.mp hd] at hx
    rw [mem_singleton.mp hx]
    exact (corner_error _ _ _).trans hρ

theorem site_error (hR : 0 < R) {x : Site} {ρ : ℝ} (hx : ‖point R x - p‖ ≤ ρ) (l : Fin 3) :
    |(x l : ℝ) - R * p l| ≤ ρ * R := by
  have h1 := (Tensor.abs_apply_le _ l).trans hx
  have h2 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [PiLp.sub_apply, Tensor.point_apply, div_sub' h2.ne', abs_div, abs_of_pos h2,
    div_le_iff₀ h2] at h1
  exact h1

/-- Uniformly over all lattice sites whose positions are in a sufficiently small
neighborhood of a given pair on a coordinate line. -/
theorem axial_continuity (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : Chain.IsFree i j ν)
    (hpq : ∀ l, l ≠ a → p l = q l) (hne : p a ≠ q a) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R : ℕ in atTop, ∀ x y : Site, ‖point R x - p‖ ≤ ρ → ‖point R y - q‖ ≤ ρ →
      |mean i j ν R [.pole true x, .pole false y] - read i j ν [.pole true p, .pole false q] R| ≤ ε := by
  let t := |q a - p a|
  have ht : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  let D := 2 * (‖p‖ + ‖q‖ + t)
  have hD : 0 ≤ D := by unfold D; positivity
  have htD : t / 32 ≤ D / 2 := by unfold D; linarith [norm_nonneg p, norm_nonneg q]
  have hp (l) : |p l| ≤ D / 2 := by unfold D; linarith [Tensor.abs_apply_le p l, norm_nonneg q]
  have hq (l) : |q l| ≤ D / 2 := by unfold D; linarith [Tensor.abs_apply_le q l, norm_nonneg p]
  obtain ⟨M, R₀, hM, hb⟩ := word_continuous (hf.bounded h hij) h 1 one_pos hD 1 hpq hne hp hq
  let κ := min (t / 128) (ε / M)
  let ρ := κ / 4
  have hκ : 0 < κ := by unfold κ; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρκ : ρ ≤ t / 32 := by unfold ρ; linarith [show κ ≤ t / 128 from min_le_left _ _]
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ρ)] with R hR hR0 hR' x y hx hy
  have hR1 := (div_le_iff₀' hρ).mp hR'
  have h2 := hR1.trans (mul_le_mul_of_nonneg_right hρκ (Nat.cast_nonneg R))
  obtain ⟨hV, hVp⟩ := one_pole R h2 htD hD hp true
  obtain ⟨hW, hWq⟩ := one_pole R h2 htD hD hq false
  let d := corner R p - x + y - corner R q
  have hd (l) : |(d l : ℝ)| ≤ κ * R := by
    simp only [d, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
    have h3 := abs_le.mp (site_error hR0 hx l)
    have h4 := abs_le.mp (site_error hR0 hy l)
    have h5 := abs_le.mp (corner_error R p l)
    have h6 := abs_le.mp (corner_error R q l)
    have h7 : 4 * ρ = κ := by unfold ρ; ring
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h3 := (hb R hR _ _ d κ le_rfl le_rfl hV hW hVp hWq hκ.le (min_le_left _ _) hd).trans
    ((le_div_iff₀' hM).mp (min_le_right _ _))
  rw [← mean_push h.stationary [.pole true x, .pole false y] (corner R p - x)]
  simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Atom.push, d,
    sub_add_cancel, Chain.read, Piece.atom] using h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
