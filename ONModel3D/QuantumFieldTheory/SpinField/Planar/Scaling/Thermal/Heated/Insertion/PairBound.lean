module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Cumulant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.NormNum

/-! Two spaced bonds in the compact table at a small dose. The covariance
in the critical thermal unit is bounded by one constant for all large
meshes and all positions of the pair. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation PowerSeries
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Exterior.Forest (Spaced Pinned pinnedSites)
open Dose hiding Forest
open Dose.Forest (thermal gap gain exponent mass series)
open Exclusion (majorant)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {k₀ M R q : ℕ} {C d t B c : ℝ} {P : PowerSeries ℝ}

private theorem value_bound (hB : 0 < B) (hc : 0 < c) (h : ∀ n, ‖coeff n P‖ ≤ majorant B c n)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Summable (term P t) ∧ |value P t| ≤ majorant B c 0 + tail B c := by
  obtain ⟨hs,he⟩ := series_bound hB hc h ht
  refine ⟨hs,?_⟩
  have h₀ := h 0
  rw [coeff_zero_eq_constantCoeff_apply,Real.norm_eq_abs] at h₀
  have ht' := mul_le_of_le_one_left (tail_nonneg hB c) ht.2
  have hh := abs_sub_abs_le_abs_sub (value P t) (constantCoeff P)
  linarith only [hh,he,h₀,ht']

private theorem empty_spaced {z : Fin q → LatticeBond} (h : Spaced R d z) (hR : 0 < R)
    (X : Config 2 (0+0)) : Spaced R d (Fin.append z (pinnedSites R hR X)) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h.1 i
    | right i => exact Fin.elim0 (i : Fin 0)
  induction i using Fin.addCases with
  | right i => exact Fin.elim0 (i : Fin 0)
  | left i =>
    induction j using Fin.addCases with
    | right j => exact Fin.elim0 (j : Fin 0)
    | left j =>
      rw [Fin.append_left,Fin.append_left]
      exact h.2 i j fun e => hij (congrArg _ e)

private theorem small : exponent (11/4) 12 < 3 := by norm_num [exponent]

variable (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hC : 0 < C) (hf : Dose.Transport.Flow ν k₀ C)

include hν hp hb hC hf

private theorem bonds_bound (M q : ℕ) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop, ∀ z : Fin q → LatticeBond, Spaced R d z →
      ∀ n, ‖coeff n (pinnedSeries ν (Unit.T ν) M R 12 z 1)‖ ≤ majorant B (gain (11/4) 12) n := by
  obtain ⟨A,hA,h⟩ := estimate hν hS hp hb hC hf M q 0 hd hd'
  obtain ⟨B,hB,hB'⟩ := Exterior.Forest.coefficient_bound M (q+(0+0)) (by norm_num : 0 < 12)
    (by norm_num) small hA hd hd'
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with R hR hR' z hz n
  let X : Config 2 (0+0) := fun i => Fin.elim0 i
  have hs := empty_spaced hz hR' X
  have h' := hR hR' z X hs n
  have he : Exterior.insertion ν S p R hR' X = 1 := by
    funext σ
    simp [Exterior.insertion,Exterior.gridWord,Exterior.signal,
      StatisticalMechanics.PhaseDiagram.XY.re]
  rw [he] at h'
  rw [pinnedSeries,coeff_mk]
  exact hB' n R hR' _ hs _ h'

private theorem joined_bound (M : ℕ) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop, ∀ z : Fin 2 → LatticeBond, Spaced R d z →
      ∀ n, ‖coeff n (series M R (joined ν (Unit.T ν) M R 12 z Finset.univ))‖ ≤
        majorant B (gain (11/4) 12) n := by
  obtain ⟨_,hV,hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  obtain ⟨_,hk,_,hH,hl⟩ := hb.local_prediction hν hp Current.bounded_twist hC hf M 12 (by decide)
  obtain ⟨⟨E,hE,hlow⟩,_⟩ := Dose.Induction.twelve hν hS hp (hb.onClusters hν hp)
    (fun _ he => he.2) hV (eventually_atTop.mpr ⟨2,hv⟩) hk hH hl
  have hQ : 0 < Dose.Cumulant.mark 1 (11/4) d := Real.exp_pos _
  obtain ⟨B,hB,hB'⟩ := Exterior.Forest.coefficient_bound M 2 (by norm_num : 0 < 12)
    (by norm_num) small (C := (E+1) * Dose.Cumulant.mark 1 (11/4) d) (by positivity) hd hd'
  refine ⟨B,hB,?_⟩
  filter_upwards [hlow,eventually_gt_atTop 0] with R hR hR' z hz n
  have hg : d * R ≤ gap (z 0) (z 1) := (hz.2 0 1 (by decide)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hlow' : Dose.Cumulant.Low ν (Unit.T ν) M R 12 (11/4) (E+1) := by
    intro I _ _ x A hA hK
    obtain ⟨u,hu,hh⟩ := hR x A hA hK
    refine ⟨u,hu,fun i hi j hj => (hh i hi j hj).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hE (le_add_of_nonneg_right zero_le_one) _) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  rw [series,coeff_mk]
  exact hB' n R hR' z hz _ (joined_pinned hlow' hR' (by norm_num) (by positivity) hd hg n)

theorem pair_bound (M : ℕ) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ R : ℕ in atTop, ∀ z : Fin 2 → LatticeBond,
      Spaced R d z → ∀ t ∈ Set.Icc 0 δ,
        let τ := (table ν (Unit.T ν) M R t).toMeasure
        let θ := fun i => thermal ν (Unit.T ν) M R (z i)
        |(∫ σ, θ 0 σ * θ 1 σ ∂τ) - (∫ σ, θ 0 σ ∂τ) * ∫ σ, θ 1 σ ∂τ| ≤ A := by
  have hc : 0 < gain (11/4) 12 := by norm_num [gain]
  obtain ⟨B₀,hB₀,h₀⟩ := bonds_bound hν hp hb hC hf M 0 hd hd'
  obtain ⟨B₁,hB₁,h₁⟩ := bonds_bound hν hp hb hC hf M 1 hd hd'
  obtain ⟨B₂,hB₂,h₂⟩ := bonds_bound hν hp hb hC hf M 2 hd hd'
  obtain ⟨B₃,hB₃,h₃⟩ := joined_bound hν hp hb hC hf M hd hd'
  let L (B : ℝ) := majorant B (gain (11/4) 12) 0 + tail B (gain (11/4) 12)
  have hL {B : ℝ} (hB : 0 < B) : 0 ≤ L B :=
    add_nonneg (by unfold majorant; positivity) (tail_nonneg hB _)
  let w := tail B₀ (gain (11/4) 12)
  have hw : 0 ≤ w := tail_nonneg hB₀ _
  let δ := min 1 (1 / (2*(w+1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨2 * L B₂ + 4 * (L B₁ * L B₁) + L B₃ + 1,δ,?_,hδ,min_le_left _ _,?_⟩
  · have := mul_nonneg (hL hB₁) (hL hB₁)
    linarith only [hL hB₂,hL hB₃,this]
  filter_upwards [h₀,h₁,h₂,h₃,eventually_gt_atTop 0] with R r₀ r₁ r₂ r₃ hR z hz t ht
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hs₀ : Spaced R d (fun i : Fin 0 => (Fin.elim0 i : LatticeBond)) :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hs₁ (i : Fin 2) : Spaced R d (fun _ : Fin 1 => z i) :=
    ⟨fun _ => hz.1 i,fun a b hab => (hab (Subsingleton.elim _ _)).elim⟩
  have hone : Continuous (1 : SpinConfiguration 2 → ℝ) := continuous_const
  have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  have he : pinnedSeries ν (Unit.T ν) M R 12 (fun i : Fin 0 => (Fin.elim0 i : LatticeBond)) 1 =
      dressed ν (Unit.T ν) M R 12 1 := by
    rw [pinnedSeries_eq hR _ hone,hu,Finset.sum_singleton,absorbed_empty]
    simp only [Finset.univ_eq_empty,Finset.compl_empty,Finset.prod_empty,one_mul,dressed]
  have q₀ := r₀ _ hs₀
  rw [he] at q₀
  obtain ⟨s₀,b₀⟩ := series_bound hB₀ hc q₀ ht'
  have hconst : constantCoeff (dressed ν (Unit.T ν) M R 12 1) = 1 := by
    rw [dressed,map_mul,Dose.Forest.constant_series _ _ (Dose.Cumulant.vacuum_empty _ _ _ _ _),
      Dose.source_zero,one_mul]
    simp
  rw [hconst] at b₀
  have hhalf : t * w ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (ht.2.trans (min_le_right _ _)) hw).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hw]
  have hD : 1/2 ≤ value (dressed ν (Unit.T ν) M R 12 1) t := by
    linarith only [(abs_le.mp b₀).1,hhalf]
  have hD' : 0 < value (dressed ν (Unit.T ν) M R 12 1) t := by linarith only [hD]
  obtain ⟨s₁,b₁⟩ := value_bound hB₁ hc (r₁ _ (hs₁ 0)) ht'
  obtain ⟨s₁',b₁'⟩ := value_bound hB₁ hc (r₁ _ (hs₁ 1)) ht'
  obtain ⟨s₂,b₂⟩ := value_bound hB₂ hc (r₂ _ hz) ht'
  obtain ⟨s₃,b₃⟩ := value_bound hB₃ hc (r₃ _ hz) ht'
  have hcov := pair_covariance hR z s₀ hD'.ne' (fun i => by
    fin_cases i
    · exact s₁
    exact s₁') s₂ s₃
  dsimp only at hcov ⊢
  rw [hcov]
  have hdiv {x l : ℝ} (hx : |x| ≤ l) :
      |x / value (dressed ν (Unit.T ν) M R 12 1) t| ≤ 2*l := by
    rw [abs_div,abs_of_pos hD',div_le_iff₀ hD']
    nlinarith only [hx,hD,abs_nonneg x]
  have e₁ := hdiv b₂
  have e₂ := mul_le_mul (hdiv b₁) (hdiv b₁') (abs_nonneg _)
    (mul_nonneg zero_le_two (hL hB₁))
  rw [← abs_mul] at e₂
  have e₃ := abs_add_le (value (pinnedSeries ν (Unit.T ν) M R 12 z 1) t /
      value (dressed ν (Unit.T ν) M R 12 1) t -
    value (pinnedSeries ν (Unit.T ν) M R 12 (fun _ : Fin 1 => z 0) 1) t /
      value (dressed ν (Unit.T ν) M R 12 1) t *
    (value (pinnedSeries ν (Unit.T ν) M R 12 (fun _ : Fin 1 => z 1) 1) t /
      value (dressed ν (Unit.T ν) M R 12 1) t))
    (value (series M R (joined ν (Unit.T ν) M R 12 z Finset.univ)) t)
  have e₄ := abs_sub (value (pinnedSeries ν (Unit.T ν) M R 12 z 1) t /
      value (dressed ν (Unit.T ν) M R 12 1) t)
    (value (pinnedSeries ν (Unit.T ν) M R 12 (fun _ : Fin 1 => z 0) 1) t /
      value (dressed ν (Unit.T ν) M R 12 1) t *
    (value (pinnedSeries ν (Unit.T ν) M R 12 (fun _ : Fin 1 => z 1) 1) t /
      value (dressed ν (Unit.T ν) M R 12 1) t))
  change _ ≤ 2 * L B₂ + 4 * (L B₁ * L B₁) + L B₃ + 1
  change |_| ≤ L B₃ at b₃
  change |_| ≤ 2 * L B₂ at e₁
  change |_| ≤ 2 * L B₁ * (2 * L B₁) at e₂
  linarith only [e₁,e₂,e₃,e₄,b₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
