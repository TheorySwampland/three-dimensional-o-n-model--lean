module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Recenter

/-!
# Uniform twelfth moments of the bond array

The second moment of the wall prediction of a bond array is already
uniform at its own scale. Averaging over translates of smaller arrays
and choosing the scale ratio large closes a recursion for the twelfth
moment with the same exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Fixed.Gap.Screen.Flow
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {r s n : ℕ} {A C U V δ q : ℝ} {i : Fin 3} {a : Site → ℝ}

/-- The twelfth moment of the prediction of every bounded bond array. -/
def ValidTwelve (U : ℝ) (r : ℕ) : Prop :=
  ∀ i : Fin 3, ∀ a : Site → ℝ, (∀ x, |a x| ≤ 1) →
    normMoment (3*r) 12 (wall (3*r) (array r i a)) ≤ U * (r:ℝ)^12

theorem ValidTwelve.mono {U' : ℝ} (h : ValidTwelve U r) (hU : U ≤ U') : ValidTwelve U' r :=
  fun i a ha => (h i a ha).trans (mul_le_mul_of_nonneg_right hU (by positivity))

theorem initial_twelve (N : ℕ) : ∃ U : ℝ, 0 < U ∧ ∀ r : ℕ, 0 < r → r ≤ N → ValidTwelve U r := by
  choose m hm using fun i : Fin 3 => (atom_local i).bounded.2
  obtain ⟨D, hD⟩ := (Set.finite_range m).bddAbove
  have h (i : Fin 3) (σ : SpinConfiguration 2) : |atom i σ| ≤ D :=
    (hm i σ).trans (hD (Set.mem_range_self i))
  have h₀ : 0 ≤ D := (abs_nonneg _).trans (h 0 (exterior 0))
  let U := ((box N).card:ℝ) * D
  refine ⟨U^12+1, by positivity, ?_⟩
  intro r hr hrN i a ha
  have hu (σ : SpinConfiguration 2) : |array r i a σ| ≤ U := by
    simp only [array, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ box r, D := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (h i _)
      _ ≤ U := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (Cut.box_subset hrN))) h₀
  have hs := Displacement.Report.estimate (3*r) hu
  have hi := ((array_local hr i a).wall (by positivity)).int_pow (3*r) 12
  have hh := integral_mono hi (integrable_const (U^12)) (fun σ =>
    pow_le_pow_left₀ (abs_nonneg _) (hs σ) 12)
  rw [integral_const, probReal_univ, one_smul] at hh
  exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hr))))

theorem wall_twelfth (hr : 0 < r) {X : Observable} (hX : IsBoundedObservable X) :
    normMoment r 12 (wall r X) ≤ normMoment r 12 X := by
  have h₁ : DependsOn (fun _ : SpinConfiguration 2 => (1:ℝ)) (cubeWall r : Set Site) :=
    fun _ _ _ => rfl
  have hh := power_wall (by decide : 2 ≤ 2*12) hr hX (.of_continuous continuous_const)
    h₁ (fun _ => zero_le_one)
  simpa only [power_twice, mul_one] using! hh

/-- One step from the inner radius s to the outer radius r. -/
theorem step_twelve (hc : Costs n C A) (hn : n ≤ s) (hr : 3*s ≤ r)
    (hU : ValidTwelve U s) (hV : SquareAt V s) (hδ : 0 < δ) :
    ValidTwelve ((25:ℝ)^36 * ((s:ℝ)/r)^12 * classBound C U V δ ((4 * ((r:ℝ)/s))^3)) r := by
  intro i a ha
  have hs : 0 < s := by have := hc.lower; omega
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let F := fun x => (s:ℝ)⁻¹ • piece r s i a x
  have hF (x) : Posterior.Local (3*s) (F x) := (piece_local hs r i a x).smul _
  have hF₁ (x) : normMoment (3*s) 12 (F x) ≤ U := by
    rw [normMoment_smul, abs_of_pos (inv_pos.mpr hs'), inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact (hU i _ (cellWeight_le ha r x)).trans_eq (mul_comm _ _)
  have hF₂ (x) : normMoment (3*s) 2 (F x) ≤ V := by
    rw [normMoment_smul, abs_of_pos (inv_pos.mpr hs'), inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact (hV i _ (cellWeight_le ha r x)).trans_eq (mul_comm _ _)
  have hG := aggregate_twelfth hc hn (by omega : 2*s ≤ r) hF hF₁ hF₂ hδ
  have he : aggregate r F = (s:ℝ)⁻¹ • aggregate r (piece r s i a) := by
    funext σ
    simp only [aggregate, F, Finset.sum_apply, Pi.smul_apply, push, Function.comp_apply,
      smul_eq_mul, Finset.mul_sum]
  have hP : IsBoundedObservable (aggregate r (piece r s i a)) :=
    aggregate_bounded (fun x => (piece_local hs r i a x).bounded) r
  let N := ((box s).card : ℝ)
  have hN : (2*(s:ℝ))^3 ≤ N := by
    simp only [N, StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hN₀ : 0 < N := (by positivity : (0:ℝ) < (2*(s:ℝ))^3).trans_le hN
  let Y := wall (3*r) (array r i a)
  let Q := classBound C U V δ ((4 * ((r:ℝ)/s))^3)
  have hQ : 0 ≤ Q := by
    have hU₀ := (normMoment_nonneg _ _ _).trans (hF₁ 0)
    have hV₀ := (normMoment_nonneg _ _ _).trans (hF₂ 0)
    exact classBound_nonneg hc.pos.le hU₀ hV₀ hδ (by positivity)
  have h₁ : N^12 * normMoment (3*r) 12 Y ≤ normMoment (3*r) 12 (aggregate r (piece r s i a)) := by
    have hw := wall_twelfth (by omega : 0 < 3*r) hP
    rw [← wall_refine hs hr i a, normMoment_smul, abs_of_pos hN₀] at hw
    exact hw
  have h₂ : normMoment (3*r) 12 (aggregate r (piece r s i a)) ≤
      (s:ℝ)^12 * ((((49 * s : ℕ) : ℝ)^3)^12 * Q) := by
    rw [he, normMoment_smul, abs_of_pos (inv_pos.mpr hs'), inv_pow,
      inv_mul_le_iff₀ (by positivity)] at hG
    exact hG
  have h₃ : ((49 * s : ℕ) : ℝ)^3 ≤ (25:ℝ)^3 * N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hN (by positivity))
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h₄ : N^12 * normMoment (3*r) 12 Y ≤ N^12 * ((25:ℝ)^36 * (s:ℝ)^12 * Q) := by
    refine h₁.trans (h₂.trans ?_)
    have h₅ := pow_le_pow_left₀ (by positivity) h₃ 12
    calc
      _ ≤ (s:ℝ)^12 * (((25:ℝ)^3 * N)^12 * Q) := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  refine (le_of_mul_le_mul_left h₄ (by positivity)).trans_eq ?_
  change (25:ℝ)^36 * (s:ℝ)^12 * Q = (25:ℝ)^36 * ((s:ℝ)/r)^12 * Q * (r:ℝ)^12
  rw [div_pow]
  field_simp

private theorem close_budget {C V : ℝ} (hC : 0 < C) (hV : 0 < V) :
    ∃ M : ℕ, 64 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, 0 < T ∧ ∀ U q : ℝ, T ≤ U → M ≤ q → q ≤ 2*M →
      (25:ℝ)^36 * (q⁻¹)^12 * classBound C U V δ ((4*q)^3) ≤ U := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 64 (4 * ((25:ℝ)^36 * 64 * C)))
  have hM₁ : (64:ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM₂ : 4 * ((25:ℝ)^36 * 64 * C) < M := (le_max_right _ _).trans_lt hM
  have hM₀ : (0:ℝ) < M := by linarith
  let N := (4*(2*(M:ℝ)))^3
  have hN : 0 < N := by positivity
  let E := (25:ℝ)^36 * (12 * N^13 * C^2 * (1+V))
  have hE : 0 < E := by positivity
  refine ⟨M, by exact_mod_cast hM₁.le, (4*E)⁻¹, by positivity, 4*E*(4*E)^11, by positivity, ?_⟩
  intro U q hU hq hq'
  have hq₀ : 0 < q := hM₀.trans_le hq
  have hq₁ : 1 ≤ q := by linarith
  have hU₀ : 0 < U := (by positivity : 0 < 4*E*(4*E)^11).trans_le hU
  have hp : (q⁻¹)^12 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq₁)
  have hn : (4*q)^3 ≤ N := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h₁ : (25:ℝ)^36 * (q⁻¹)^12 * ((4*q)^3 * (C*U)) ≤ U/4 := by
    have he : (q⁻¹)^12 * (4*q)^3 = 64 * (q⁻¹)^9 := by
      field_simp
      norm_num
    have hi : (q⁻¹)^9 ≤ (M:ℝ)⁻¹ := by
      refine (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq₁) (by decide)).trans ?_
      exact inv_anti₀ hM₀ hq
    calc
      _ = (25:ℝ)^36 * 64 * C * (q⁻¹)^9 * U := by linear_combination (25:ℝ)^36 * C * U * he
      _ ≤ (25:ℝ)^36 * 64 * C * (M:ℝ)⁻¹ * U := by gcongr
      _ ≤ 1/4 * U := by
        refine mul_le_mul_of_nonneg_right ?_ hU₀.le
        rw [← div_eq_mul_inv, div_le_iff₀ hM₀]
        linarith
      _ = U/4 := by ring
  let W := (4*E)⁻¹*U + (((4*E)⁻¹)⁻¹)^11
  have hW : 0 ≤ W := by positivity
  have h₂ : (25:ℝ)^36 * (q⁻¹)^12 * (12 * ((4*q)^3)^11 * ((4*q)^3 * ((4*q)^3 *
      (C^2 * (W * (1+V)))))) ≤ E * W := by
    calc
      _ = (25:ℝ)^36 * (q⁻¹)^12 * (12 * ((4*q)^3)^13 * C^2 * (1+V)) * W := by ring
      _ ≤ (25:ℝ)^36 * 1 * (12 * N^13 * C^2 * (1+V)) * W := by gcongr
      _ = E * W := by simp only [E]; ring
  have h₃ : E * W ≤ U/2 := by
    have ha : E * ((4*E)⁻¹ * U) = U/4 := by field_simp
    have hb : E * (((4*E)⁻¹)⁻¹)^11 ≤ U/4 := by
      rw [inv_inv]
      linarith
    simp only [W, mul_add]
    linarith
  rw [classBound, mul_add]
  linarith

/-- Twelfth moments at every positive radius. -/
theorem all_twelve (ht : Current.BoundedTwist) (hp : BoundedPrediction) :
    ∃ U : ℝ, 0 < U ∧ ∀ r : ℕ, 0 < r → ValidTwelve U r := by
  obtain ⟨V, hV, hv⟩ := bounded_square ht hp
  obtain ⟨n, C, A, hc⟩ := costs ht
  obtain ⟨M, hM, δ, hδ, T, hT, hB⟩ := close_budget hc.pos hV
  obtain ⟨T', hT', hinit⟩ := initial_twelve (M*n)
  let U := max T' T
  have hU : 0 < U := hT'.trans_le (le_max_left _ _)
  refine ⟨U, hU, ?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases le_total r (M*n) with h | h
    · exact (hinit _ hr h).mono (le_max_left _ _)
    obtain ⟨hs, hh, hw, hl, hq⟩ := scales hc.lower hM h
    have h₀ : 0 < r/M := by have := hc.lower; omega
    have h₀' : (0:ℝ) < ((r/M : ℕ) : ℝ) := by exact_mod_cast h₀
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    refine (step_twelve hc hs hw (ih _ hl h₀) (hv _ h₀) hδ).mono ?_
    have hq₁ : (M:ℝ) ≤ (r:ℝ)/((r/M : ℕ) : ℝ) := by
      rw [le_div_iff₀ h₀']
      exact_mod_cast hh
    have hq₂ : (r:ℝ)/((r/M : ℕ) : ℝ) ≤ 2*M := by rwa [div_le_iff₀ h₀']
    have he := hB U _ (le_max_right _ _) hq₁ hq₂
    rwa [inv_div] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment
end
