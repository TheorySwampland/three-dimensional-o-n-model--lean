module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Test

/-! The local observable whose pairing is the contraction error.
Its reflected square splits into the two reflected tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {f g : Fin N → ℝ} {x : Site} {w : Site →₀ ℝ} {b : Bool}

def residual (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (b : Bool) (f g : Fin N → ℝ) (w : Site →₀ ℝ) (x : Site) (σ : SpinConfiguration N) :=
  wave i j ν R f w σ * value i j ν R [⟨b,g,x⟩] σ -
    (multiplier i j ν R b f g : ℂ) * value i j ν R (relic b g x) σ

theorem continuous_residual : Continuous (residual i j ν R b f g w x) :=
  ((continuous_wave _ _ _ _ _ _).mul (continuous_value _)).sub
    (continuous_const.mul (continuous_value _))

theorem residual_integral (W : List (Label N)) :
    (∫ σ, residual i j ν R b f g w x σ * value i j ν R W σ ∂ν.toMeasure).re =
      defect i j ν R b f g w x W := by
  simp only [residual,sub_mul,mul_assoc,← value_append,List.cons_append,List.nil_append]
  rw [integral_sub,integral_const_mul,Complex.sub_re,Complex.re_ofReal_mul,defect,probe_integral,mean]
  · exact ((continuous_wave _ _ _ _ _ _).mul
      (continuous_value _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (continuous_const.mul (continuous_value _)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem wave_image (θ : Site → Site) (σ : SpinConfiguration N) :
    conj (wave i j ν R f w (σ ∘ θ)) = wave i j ν R (-f) (w.mapDomain θ) σ := by
  have he (x : Site) : conj ((leg f x).value i j ν R (σ ∘ θ)) =
      (leg (-f) (θ x)).value i j ν R σ := by
    simp only [leg,Label.value,Bool.false_eq_true,ite_false,look_neg,map_div₀,Complex.conj_ofReal]
    rfl
  change conj (w.sum fun x c => (c : ℂ) * (leg f x).value i j ν R (σ ∘ θ)) =
    (w.mapDomain θ).sum (fun x c => (c : ℂ) * (leg (-f) x).value i j ν R σ)
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [Finsupp.sum,map_sum,map_mul,Complex.conj_ofReal,he]

theorem residual_image (θ : Site → Site) (σ : SpinConfiguration N) :
    conj (residual i j ν R b f g w x (σ ∘ θ)) =
      (∑ y ∈ (w.mapDomain θ).support, (w.mapDomain θ y : ℂ) *
        value i j ν R [leg (-f) y,⟨b,-g,θ x⟩] σ) -
        (multiplier i j ν R b f g : ℂ) * value i j ν R (relic b (-g) (θ x)) σ := by
  have h1 : conj (value i j ν R [⟨b,g,x⟩] (σ ∘ θ)) = value i j ν R [⟨b,-g,θ x⟩] σ := by
    rw [← value_push,← value_flip]
    rfl
  have h2 : conj (value i j ν R (relic b g x) (σ ∘ θ)) =
      value i j ν R (relic b (-g) (θ x)) σ := by
    rw [← value_push,← value_flip]
    cases b <;> rfl
  rw [residual,map_sub,map_mul,map_mul,wave_image,h1,h2,Complex.conj_ofReal]
  simp only [wave,Finset.sum_mul,mul_assoc,value_cons]

theorem residual_echo (n : Normal) (k : ℤ) :
    echo ν n k (residual i j ν R b f g w x) =
      let θ := n.mirror k
      (∑ y ∈ (w.mapDomain θ).support, w.mapDomain θ y *
        defect i j ν R b f g w x [leg (-f) y,⟨b,-g,θ x⟩]) -
        multiplier i j ν R b f g * defect i j ν R b f g w x (relic b (-g) (θ x)) := by
  let O := residual i j ν R b f g w x
  let θ := n.mirror k
  let v := w.mapDomain θ
  let A (y : Site) := [leg (-f) y,Label.mk b (-g) (θ x)]
  let B := relic b (-g) (θ x)
  let c := multiplier i j ν R b f g
  have hO : Continuous O := continuous_residual
  have h1 (σ) : O σ * conj (O (σ ∘ θ)) =
      (∑ y ∈ v.support, (v y : ℂ) * (O σ * value i j ν R (A y) σ)) -
        (c : ℂ) * (O σ * value i j ν R B σ) := by
    simp only [O,residual_image,mul_sub,Finset.mul_sum,v,A,c,B]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _) (mul_left_comm _ _ _)
  have hi (y : Site) : Integrable
      (fun σ => (v y : ℂ) * (O σ * value i j ν R (A y) σ)) ν.toMeasure :=
    (continuous_const.mul (hO.mul (continuous_value _))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => (c : ℂ) * (O σ * value i j ν R B σ)) ν.toMeasure :=
    (continuous_const.mul (hO.mul (continuous_value _))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun σ => ∑ y ∈ v.support,
      (v y : ℂ) * (O σ * value i j ν R (A y) σ)) ν.toMeasure :=
    integrable_finsetSum _ fun y _ => hi y
  change (∫ σ, (O σ * conj (O (σ ∘ θ))).re ∂ν.toMeasure) =
    (∑ y ∈ v.support, v y * defect i j ν R b f g w x (A y)) - c * defect i j ν R b f g w x B
  simp only [h1]
  have ht := integral_re (hk.sub hj)
  simp only [Pi.sub_apply] at ht
  refine ht.trans ?_
  change (∫ σ, (∑ y ∈ v.support, (v y : ℂ) * (O σ * value i j ν R (A y) σ)) -
    (c : ℂ) * (O σ * value i j ν R B σ) ∂ν.toMeasure).re = _
  rw [integral_sub hk hj,integral_finsetSum _ fun y _ => hi y,
    integral_const_mul,Complex.sub_re,Complex.re_sum,Complex.re_ofReal_mul]
  simp only [integral_const_mul,Complex.re_ofReal_mul,O,residual_integral]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
