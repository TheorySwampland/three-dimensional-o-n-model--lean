module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Project

/-! Split off the past factor, which may be absent, from every tower test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

variable {A β : ℝ} {F : SpinConfiguration N → ℝ} {C T : Finset (Option ι)}
  {G : Option ι → SpinConfiguration N → ℝ} {B : Option ι → ℝ}

theorem split (T : Finset (Option ι)) (B : Option ι → ℝ) :
    ∏ k ∈ T, B k = (∏ j ∈ T.eraseNone, B (some j)) * if none ∈ T then B none else 1 := by
  have he : ∏ j ∈ T.eraseNone, B (some j) = ∏ j ∈ T.erase none, B j :=
    (prod_map _ Function.Embedding.some B).symm.trans (by rw [map_some_eraseNone])
  rw [he]
  split
  · exact (prod_erase_mul _ _ ‹_›).symm
  · rw [erase_eq_of_notMem ‹_›,mul_one]

@[instance_reducible] def field (x : ι → Site) (N : ℕ+) (p : ℤ) (u : ℕ) :
    Option ι → MeasurableSpace (SpinConfiguration N)
  | none => past N p
  | some j => sites (ball (x j) u)

variable [Fintype ι]

theorem separate (h : Threshold.BoundaryState β ν) (hp : P.Fits) (ht : Room P ι) (hQ : (rated P k).Fits)
    (hq : 2 ≤ q) (hk : P.K = k*q) (hx : Zone P.M P.L p x)
    (hr : 1 ≤ r) (hrl : r ≤ l) (hj : l ≤ P.J)
    (hf : Apart x ∅ (P.gap l) C i) (hd : T ⊆ C.erase (some i))
    (hF : Measurable[sites (ball (x i) (radius P l))] F) (hA : ∀ σ, |F σ| ≤ A)
    (hG : ∀ j ∈ T, Measurable[field x N p (radius P l) j] (G j) ∧
      0 ≤ B j ∧ ∀ σ, |G j σ| ≤ B j) :
    |∫ σ, (F σ - avg Model.move (kernel P.K P.M r) F σ) * ∏ u ∈ T, G u σ ∂ν.toMeasure| ≤
      (√((rated P k).gain l))^q * (A * ∏ u ∈ T, B u) := by
  let X := fun j => G (some j)
  let H := fun j => B (some j)
  let Z := fun σ => if none ∈ T then G none σ else 1
  let b := if none ∈ T then B none else 1
  have hi : i ∉ T.eraseNone := fun hi => notMem_erase _ _ (hd (mem_eraseNone.mp hi))
  have hz : Measurable[past N p] Z ∧ ∀ σ, |Z σ| ≤ b := by
    unfold Z b
    by_cases hn : none ∈ T
    · simp only [ite_eq_left hn]
      exact ⟨(hG _ hn).1,(hG _ hn).2.2⟩
    simp [hn]
  have hX : Reads T.eraseNone x (radius P l) X H :=
    ⟨fun j hj => (hG _ (mem_eraseNone.mp hj)).1,fun j hj => (hG _ (mem_eraseNone.mp hj)).2.2⟩
  have he := square h hp ht hx hr hrl hj hi (fun j hj =>
    (mem_erase.mp (hd (mem_eraseNone.mp hj))).2) hf hF hA hX
  have ha := (abs_nonneg _).trans (hA ν.toMeasure.nonempty_of_neZero.some)
  have hn := mul_nonneg ha hX.prod_nonneg
  let Y := fun σ => ∏ j ∈ insert i T.eraseNone, Mirror.Merge.probe i (kernel P.K P.M r) F X j σ
  have hy : Tame Y := prod_tame (probe_expand hi hX hF hA hp hr hrl)
  have hp' := hQ.gain_pos l
  have hm := test hy hz.1 hz.2 (mul_nonneg (pow_nonneg (Real.sqrt_nonneg ((rated P k).gain l)) q) hn)
    (he.trans (by
      rw [mul_pow (√((rated P k).gain l)^q),← pow_mul,pow_mul',Real.sq_sqrt hp'.le]
      exact mul_le_mul_of_nonneg_right (pay hp hq hk l) (sq_nonneg _)))
  refine le_trans (le_of_eq ?_) (hm.trans_eq ?_)
  · refine congrArg abs (integral_congr_ae (.of_forall fun σ => ?_))
    dsimp only [Y]
    rw [probed hi,split T (fun k => G k σ),mul_assoc]
  rw [split T B,mul_assoc,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
