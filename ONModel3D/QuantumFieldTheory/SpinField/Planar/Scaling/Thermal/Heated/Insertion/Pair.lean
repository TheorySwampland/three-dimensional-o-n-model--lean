module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Absorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The covariance of two fixed bonds in the compact table. Next to the
corrected words there is one more term, the joint cumulant series of the
pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open MeasureTheory PowerSeries Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open OrderedPhase.Longitudinal (integral_reweight integral_weight_pos)
open Dose Dose.Forest Dose.Cumulant

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K : ℕ} {t : ℝ}

private theorem absorbed_single (z : Fin 2 → LatticeBond) (i : Fin 2) :
    absorbed ν T M R K (fun _ : Fin 1 => z i) univ = absorbed ν T M R K z {i} := by
  funext n x
  let φ : Fin n ⊕ Fin 1 ↪ Fin n ⊕ Fin 2 :=
    (Function.Embedding.refl _).sumMap ⟨fun _ => i,Function.injective_of_subsingleton _⟩
  have hφ : ((univ : Finset (Fin n)).disjSum (univ : Finset (Fin 1))).map φ =
      (univ : Finset (Fin n)).disjSum {i} := by
    ext j
    rcases j with j | j <;> simp [φ,Function.Embedding.sumMap,eq_comm]
  have hx : Sum.elim x z ∘ φ = Sum.elim x fun _ => z i := by
    funext j
    rcases j with j | j <;> rfl
  rw [absorbed,absorbed,← hφ,vacuum_map,hx]

theorem pair_covariance (hR : 0 < R) (z : Fin 2 → LatticeBond)
    (hd : Summable (term (dressed ν T M R K 1) t))
    (h₀ : value (dressed ν T M R K 1) t ≠ 0)
    (h₁ : ∀ i, Summable (term (pinnedSeries ν T M R K (fun _ : Fin 1 => z i) 1) t))
    (h₂ : Summable (term (pinnedSeries ν T M R K z 1) t))
    (h₃ : Summable (term (series M R (joined ν T M R K z univ)) t)) :
    let τ := (table ν T M R t).toMeasure
    let d := value (dressed ν T M R K 1) t
    let k := fun i => value (pinnedSeries ν T M R K (fun _ : Fin 1 => z i) 1) t
    (∫ σ, thermal ν T M R (z 0) σ * thermal ν T M R (z 1) σ ∂τ) -
        (∫ σ, thermal ν T M R (z 0) σ ∂τ) * ∫ σ, thermal ν T M R (z 1) σ ∂τ =
      value (pinnedSeries ν T M R K z 1) t / d - k 0 / d * (k 1 / d) +
        value (series M R (joined ν T M R K z univ)) t := by
  intro τ d k
  let θ (i : Fin 2) := thermal ν T M R (z i)
  have hθ (i) : Continuous (θ i) := continuous_thermal ν T M R _
  let N (X : SpinConfiguration 2 → ℝ) := source ν (score ν T M R) X
  let n (X : SpinConfiguration 2 → ℝ) := ∫ σ, X σ * Real.exp (t * score ν T M R σ) ∂ν.toMeasure
  have hN (X : SpinConfiguration 2 → ℝ) (hX : Continuous X) :
      Summable (term (N X) t) ∧ value (N X) t = n X := summable_source ν T M R hX t
  let Y : SpinConfiguration 2 → ℝ := fun σ => θ 0 σ * θ 1 σ
  have hY : Continuous Y := (hθ 0).mul (hθ 1)
  have hone : Continuous (1 : SpinConfiguration 2 → ℝ) := continuous_const
  have hpos : 0 < n 1 := by
    simp only [n,Pi.one_apply,one_mul]
    exact integral_weight_pos ν (continuous_const.mul (continuous_score ν T M R)).rexp
      fun _ => Real.exp_pos _
  have ht (X : SpinConfiguration 2 → ℝ) : ∫ σ, X σ ∂τ = n X / n 1 := by
    simp only [τ,table,n,Pi.one_apply,one_mul]
    exact integral_reweight ..
  let V := series M R (vacuum ν T M R K)
  let W (s : Finset (Fin 2)) := series M R (absorbed ν T M R K z s)
  let β := series M R (joined ν T M R K z univ)
  let D := dressed ν T M R K 1
  let P := pinnedSeries ν T M R K z 1
  let Q (i : Fin 2) := pinnedSeries ν T M R K (fun _ : Fin 1 => z i) 1
  have hQ (i) : Q i = V * N (θ i) + W {i} * N 1 := by
    have h := pinnedSeries_one (ν := ν) (T := T) (M := M) (K := K) hR
      (fun _ : Fin 1 => z i) hone
    rw [absorbed_single] at h
    simp only [Pi.one_apply,mul_one] at h
    exact h
  have hP : P = V * N Y + W {0} * N (θ 1) + W {1} * N (θ 0) + W univ * N 1 := by
    have hu : (univ : Finset (Finset (Fin 2))) = {∅,{0},{1},univ} := by decide
    have c₀ : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have c₁ : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    change pinnedSeries ν T M R K z 1 = _
    rw [pinnedSeries_eq hR z hone,hu,sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_singleton,absorbed_empty,c₀,c₁,compl_empty,compl_univ]
    simp only [prod_singleton,prod_empty,Fin.prod_univ_two,Pi.one_apply,mul_one]
    change V * N Y + (W {0} * N (θ 1) + (W {1} * N (θ 0) + W univ * N 1)) = _
    ring
  have hpair : V * W univ - W {0} * W {1} = -(β * (V * V)) := absorbed_pair z
  have hformal : (P * D - Q 0 * Q 1 + β * (D * D)) * (N 1 * N 1) =
      (D * D) * (N Y * N 1 - N (θ 0) * N (θ 1)) := by
    rw [hP,hQ,hQ]
    change (_ * (V * N 1) - _ + β * ((V * N 1) * (V * N 1))) * (N 1 * N 1) =
      ((V * N 1) * (V * N 1)) * _
    linear_combination (N 1 * N 1 * (N 1 * N 1)) * hpair
  have a := summable_mul h₂ hd
  have b := summable_mul (h₁ 0) (h₁ 1)
  have c := summable_sub a.1 b.1
  have e := summable_mul (hN 1 hone).1 (hN 1 hone).1
  have f := summable_mul hd hd
  have g := summable_mul h₃ f.1
  have g' := summable_mul (hN Y hY).1 (hN 1 hone).1
  have i := summable_mul (hN _ (hθ 0)).1 (hN _ (hθ 1)).1
  have j := summable_sub g'.1 i.1
  have hneg : Summable (term (-(β * (D * D))) t) ∧
      value (-(β * (D * D))) t = -value (β * (D * D)) t := by
    have he : term (-(β * (D * D))) t = fun n => -term (β * (D * D)) t n := by
      funext n
      simp only [term,map_neg,mul_neg]
    exact ⟨he ▸ g.1.neg,by rw [value,he,tsum_neg]; rfl⟩
  have l := summable_sub c.1 hneg.1
  rw [sub_neg_eq_add] at l
  have hv := congrArg (fun P => value P t) hformal
  rw [(summable_mul l.1 e.1).2,l.2,hneg.2,c.2,a.2,b.2,e.2,g.2,f.2,(hN 1 hone).2,
    (summable_mul f.1 j.1).2,f.2,j.2,g'.2,i.2,(hN Y hY).2,(hN 1 hone).2,(hN _ (hθ 0)).2,
    (hN _ (hθ 1)).2] at hv
  change (∫ σ, Y σ ∂τ) - (∫ σ, θ 0 σ ∂τ) * ∫ σ, θ 1 σ ∂τ = _
  rw [ht,ht,ht]
  have hd₀ : d ≠ 0 := h₀
  have hn₀ : n 1 ≠ 0 := hpos.ne'
  field_simp
  linear_combination -hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
