module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A chain of matrices on one side of a vertical plane, multiplied by its
reflection in that plane, is again a time word of contractions. Its vacuum
expectation between bounded functions of the end planes is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (lower upper level level_subset_upper)
open Recovery.Plane (face)
open Recovery.Plane.Sheet.Mirror (reflection half)
open Recovery.Plane.Sheet.Mirror.Time
open Equator.Loop.Time.Light.Plane (Whole step forward_norm)
open Equator.Plane.Bridge (Config)
open scoped ComplexInnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}

/-- One step of the lattice plane. -/
local notation "evolve" => Equator.Loop.Time.Light.Plane.forward

/-- A time word of matrices followed by pure evolution. -/
theorem Plays.span {n p : ℕ} {T : Whole ν →L[ℂ] Whole ν} (Q : Span hν n T) (hp : 1 ≤ p) :
    Plays (T * evolve hν ^ p) (n+p) Q.value where
  read := Q.future
  bounded := Q.bounded
  act U hU hm bU hm' bU' := by
    let V (σ : Config) : ℂ := U (shift (lift (n+p)) σ)
    have hV : Measurable[observed 2 (upper 0 ((n:ℤ)+1))] V := by
      refine (translate_upper hU (n+p:ℕ)).mono (observed_mono ?_) le_rfl
      intro u hu
      change ((n+p:ℕ):ℤ)+0 ≤ u 0 at hu
      change (n:ℤ)+1 ≤ u 0
      omega
    have hb : Bounded V := bU.comp _
    have hl := future_after_nonneg (m := p) hU
    have he : translate (-(n:ℤ)) V = translate (p:ℕ) U := by
      change translate (-(n:ℤ)) (translate ((n+p:ℕ):ℤ) U) = _
      rw [Recovery.Plane.Sheet.Mirror.Time.translate_add]
      congr 1
      omega
    rw [mul_apply_eq_comp]
    refine (congrArg T (future_read hν p U hU bU hl).symm).trans ?_
    refine Eq.trans (congrArg T ?_) (Q.inserts V hV hb).symm
    exact observe_congr (ν := ν) he.symm (hl.mono (observed_le 2 _) le_rfl) _ (bU.comp _) _

private theorem unit_mul {x y : ℝ} (hx : x ≤ 1) (hx' : 0 ≤ x) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_right hx' hy).trans hx

theorem place_step (a b i : ℕ) : place a b (i+1) = place a b i + 2 * (if Even i then a else b) := by
  unfold place
  by_cases h : Even i
  · have h' : ¬ Even (i+1) := by rw [Nat.even_add_one]; exact not_not.mpr h
    simp only [h,h',ite_true,ite_false]
    ring
  · have h' : Even (i+1) := by rw [Nat.even_add_one]; exact h
    simp only [h,h',ite_true,ite_false]
    ring

theorem place_zero (a b : ℕ) : place a b 0 = b := by simp [place]

theorem place_first (a b i : ℕ) : b ≤ place a b i := by
  induction i with
  | zero => rw [place_zero]
  | succ i ih => rw [place_step]; omega

variable {side : Bool} {j : Fin 3} {m : ℤ} {T T' : Whole ν →L[ℂ] Whole ν} {a b : ℕ}

/-- The alternating word of two matrices on one side of the plane. -/
theorem exists_word (hj : j ≠ 0) (z' : Tested hν side j m T') (z : Tested hν side j m T)
    (ha : 0 < a) (hb : 0 < b) (l : ℕ) :
    ∃ (n : ℕ) (A : Whole ν →L[ℂ] Whole ν) (s : TestedSpan hν side j m n A), n + b = place a b l ∧
      ∀ σ, s.value σ = ∏ i ∈ Finset.range (l+1),
        piece z'.value z.value i (shift (lift (place a b i - b)) σ) := by
  induction l with
  | zero =>
    refine ⟨0,T',z'.toTestedSpan,by rw [place_zero,zero_add],fun σ => ?_⟩
    rw [Finset.prod_range_one,place_zero,Nat.sub_self,shift_zero]
    simp only [piece,Even.zero,ite_true]
    rfl
  | succ l ih =>
    obtain ⟨n,A,s,hn,hs⟩ := ih
    have hk : 0 < if Even l then a else b := by split <;> assumption
    -- the next matrix is the one with the other parity
    have hz : ∃ (B : Whole ν →L[ℂ] Whole ν) (d : TestedSpan hν side j m 0 B),
        d.value = piece z'.value z.value (l+1) := by
      by_cases h : Even (l+1)
      · exact ⟨T',z'.toTestedSpan,by simp only [piece,h,ite_true]; rfl⟩
      · exact ⟨T,z.toTestedSpan,by simp only [piece,h,ite_false]; rfl⟩
    obtain ⟨B,d,hd⟩ := hz
    refine ⟨n + 2*(if Even l then a else b) + 0,_,TestedSpan.comp hj s d hk,?_,fun σ => ?_⟩
    · rw [place_step,← hn]
      omega
    · rw [Finset.prod_range_succ,← hs σ,← hd]
      have he : place a b (l+1) - b = n + 2*(if Even l then a else b) := by
        rw [place_step,← hn]
        omega
      rw [he]
      rfl

theorem observe_norm {V : Config → ℂ} (hm : Measurable V) (bV : Bounded V) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ σ, ‖V σ‖ ≤ K) : ‖observe ν V hm bV‖ ≤ K := by
  refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans ?_
  have hb : ∀ᵐ σ ∂ν.toMeasure, ‖(bounded_memLp ν hm bV).toLp V σ‖ ≤ K := by
    filter_upwards [(bounded_memLp ν hm bV).coeFn_toLp] with σ hσ
    rw [hσ]
    exact h σ
  refine (Lp.norm_le_of_ae_bound hK hb).trans_eq ?_
  simp [measureUnivNNReal]

theorem forward_pow_norm (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ‖evolve hν ^ n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (forward_norm hν)).trans ih)

/-- The reflected square of a chain of matrices with bounded ends. -/
theorem right_bound (hj : j ≠ 0) (z' : Tested hν side j m T') (z : Tested hν side j m T)
    (ha : 0 < a) (hb : 0 < b) {v : Config → ℂ} (hv : Measurable v) (hvd : DependsOn v (level 0 0))
    {K : ℝ} (hK : ∀ σ, ‖v σ‖ ≤ K) (k : ℕ) :
    let Φ (σ : Config) : ℂ := v σ * word z'.value z.value a b k σ * v (shift (lift (2*k*(a+b))) σ)
    ‖∫ σ, Φ σ * conj (Φ (reflection j m σ)) ∂ν.toMeasure‖ ≤ K^4 := by
  intro Φ
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK (Stress.Fixed.exterior 0))
  let g (σ : Config) : ℂ := v σ * conj (v (reflection j m σ))
  have hρ : Measurable (reflection j m) :=
    (Recovery.Plane.Sheet.Mirror.reflection_preserving hν j m).measurable
  have hgm : Measurable g := hv.mul (Complex.continuous_conj.measurable.comp (hv.comp hρ))
  have hgb (σ : Config) : ‖g σ‖ ≤ K^2 := by
    rw [norm_mul,RCLike.norm_conj,sq]
    exact mul_le_mul (hK _) (hK _) (norm_nonneg _) hK₀
  have hgd : DependsOn g (level 0 0) := by
    intro σ τ he
    refine congrArg₂ (fun x y : ℂ => x * conj y) (hvd he) (hvd fun u hu => he _ ?_)
    have hu' : u 0 = 0 := hu
    change Stiffness.Markov.mirror j m u 0 = 0
    exact (Function.update_of_ne hj.symm _ _).trans hu'
  have hface : Measurable[observed 2 (level 0 0)] g := measurable_observed hgm hgd
  have bg : Bounded g := ⟨K^2,hgb⟩
  have hsh (n : ℕ) (σ : Config) :
      reflection j m (shift (lift n) σ) = shift (lift n) (reflection j m σ) :=
    (shift_reflection hj m (n:ℤ) σ).symm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have he (σ : Config) : ‖Φ σ * conj (Φ (reflection j m σ))‖ ≤ K^4 := by
      have h₁ (τ : Config) : ‖Φ τ‖ ≤ K^2 := by
        simp only [Φ,word,mul_zero,Finset.range_zero,Finset.prod_empty,mul_one,norm_mul,sq]
        exact mul_le_mul (hK _) (hK _) (norm_nonneg _) hK₀
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_mul (h₁ _) (h₁ _) (norm_nonneg _) (sq_nonneg K)).trans_eq (by ring)
    refine (norm_integral_le_of_norm_le_const (.of_forall he)).trans_eq ?_
    simp
  obtain ⟨n,A,s,hn,hs⟩ := exists_word hj z' z ha hb (2*k-1)
  obtain ⟨C,hC,Q,hQ⟩ := s.reflected
  have hrange : 2*k-1+1 = 2*k := by omega
  rw [hrange] at hs
  have hlast : place a b (2*k-1) + b = 2*k*(a+b) := by
    have hodd : ¬ Even (2*k-1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k-1,by omega⟩
    simp only [place,hodd,ite_false]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_lt hk
    have : 2*(0+q+1)-1 = 2*q+1 := by omega
    rw [this]
    ring
  have hword (σ : Config) : word z'.value z.value a b k σ = s.value (shift (lift b) σ) := by
    rw [hs,word]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [shift_lift,Nat.add_sub_cancel' (place_first a b i)]
  have hp := (Plays.forward hν b).mul (Plays.span Q hb)
  have hN : b + (n+b) = 2*k*(a+b) := by omega
  have hg' : Measurable[observed 2 (upper 0 0)] g :=
    hface.mono (observed_mono (level_subset_upper 0 0)) le_rfl
  have hl := (hp.later hg').mono (observed_le 2 _) le_rfl
  let gc (σ : Config) : ℂ := conj (g σ)
  have hgc : Measurable[observed 2 (level 0 0)] gc := Complex.continuous_conj.measurable.comp hface
  have bgc : Bounded gc := ⟨K^2,fun σ => by simpa only [gc,RCLike.norm_conj] using hgb σ⟩
  have hi : (∫ σ, Φ σ * conj (Φ (reflection j m σ)) ∂ν.toMeasure) =
      ⟪observe ν gc (hgc.mono (observed_le 2 _) le_rfl) bgc,
        (evolve hν ^ b * (C * evolve hν ^ b)) (observe ν g hgm bg)⟫ := by
    rw [hp.act g hg' hgm bg hl (hp.later_bounded bg)]
    symm
    refine (project_inner ν _ _).trans ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(show ⇑(observe ν gc (hgc.mono (observed_le 2 _) le_rfl) bgc).val =ᵐ[ν.toMeasure] gc
        from (Lp.ext_iff.mp (project_test ν gc hgc bgc)).trans (readLp_ae ν gc hgc bgc)),
      (bounded_memLp ν hl (hp.later_bounded bg)).coeFn_toLp] with σ h₁ h₂
    rw [h₁,h₂,RCLike.inner_apply']
    simp only [gc,Complex.conj_conj,Φ,hword,hN,hQ,g,hsh,map_mul]
    ring
  rw [hi]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  have hop : ‖evolve hν ^ b * (C * evolve hν ^ b)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine unit_mul (forward_pow_norm hν b) (norm_nonneg _) ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (unit_mul hC (norm_nonneg _) (forward_pow_norm hν b))
  have h₁ : ‖observe ν gc (hgc.mono (observed_le 2 _) le_rfl) bgc‖ ≤ K^2 :=
    observe_norm _ _ (sq_nonneg K) fun σ => by simpa only [gc,RCLike.norm_conj] using hgb σ
  have h₂ := ((evolve hν ^ b * (C * evolve hν ^ b)).le_of_opNorm_le hop (observe ν g hgm bg)).trans_eq
    (one_mul _)
  refine (mul_le_mul h₁ (h₂.trans (observe_norm hgm bg (sq_nonneg K) hgb)) (norm_nonneg _)
    (sq_nonneg K)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
