module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Average

/-! All products of null directions with the same real axis have real
expectation. This permits complex multilinear extension after testing. -/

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
  {n R : ℕ} {f : Fin n → Fin N → ℝ} {x : Fin n → Site}
  {s D : Finset (Fin n)}

theorem Context.read_real (H : Context i j β ν)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (s D : Finset (Fin n)) :
    Circle.read ν (fun k => Circle.null i (f k)) x s D =
      ((Circle.read ν (fun k => Circle.null i (f k)) x s D).re : ℂ) := by
  have h1 := Circle.tendsto_turn H.state
    (Circle.continuous_looks (fun k => Circle.null i (f k)) x s D)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp
    (Circle.tendsto_pack H.state H.ne f x s D)
  refine tendsto_nhds_unique h1 (h2.congr fun m => ?_)
  rw [Function.comp_apply,Circle.turn_word,Circle.mom_pack H.ne (Circle.strength H.state m)
    (fun k l => Circle.null_dot i (f k) (f l))]
  rfl

theorem Context.integral_labels (H : Context i j β ν) (x : Fin n → Site) (f : Fin n → Fin N → ℝ)
    (hD : D ⊆ s) :
    (∫ σ, value i j ν R (labels f x s D) σ ∂ν.toMeasure) =
      (mean i j ν R (labels f x s D) : ℂ) := by
  have he (σ : SpinConfiguration N) : value i j ν R (labels f x s D) σ =
      ((∏ k ∈ s, look (Circle.null i (f k)) (x k) σ) *
        ∏ k ∈ D, look (Circle.null i (f k)) (x k) σ) /
        (((√(axial i j ν R) / √2) ^ (s \ D).card * double i j ν R ^ D.card : ℝ) : ℂ) := by
    rw [value,labels,List.map_map,Finset.prod_map_toList]
    exact product_labels i j ν R f x hD σ
  rw [mean_labels _ _ _ _ _ _ hD,Circle.word,Complex.ofReal_div,← H.read_real,Circle.read,
    ← integral_div]
  exact integral_congr_ae (.of_forall he)

theorem Context.integral_value (H : Context i j β ν) (W : List (Label N)) :
    (∫ σ, value i j ν R W σ ∂ν.toMeasure) = (mean i j ν R W : ℂ) := by
  have hp := row_labels (fun k => (W.get k).twice) (fun k => (W.get k).dir) (fun k => (W.get k).site)
  rw [row_get] at hp
  rw [mean_perm hp,funext (value_perm (i := i) (j := j) (ν := ν) (R := R) hp)]
  exact H.integral_labels _ _ (Finset.subset_univ _)

theorem Context.integral_wave (H : Context i j β ν) (v : Fin N → ℝ) (w : Site →₀ ℝ)
    (W : List (Label N)) :
    (∫ σ, wave i j ν R v w σ * value i j ν R W σ ∂ν.toMeasure) =
      (probe i j ν R v W w : ℂ) := by
  have hi (x : Site) : Integrable
      (fun σ => (w x : ℂ) * value i j ν R (leg v x :: W) σ) ν.toMeasure :=
    (continuous_const.mul (continuous_value _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [probe_sum,Complex.ofReal_sum]
  simp only [wave,Finset.sum_mul,mul_assoc,← value_cons]
  rw [integral_finsetSum _ fun k _ => hi k]
  exact Finset.sum_congr rfl fun x _ =>
    by rw [integral_const_mul,H.integral_value,Complex.ofReal_mul]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
