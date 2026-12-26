module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Wave

/-! The covariance of two ordinary labels. The nonnegative real matching formula
separates the dependence on the internal directions from the positions. -/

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
  {n : ℕ} {f g : Fin N → ℝ}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Selector.Circle (wire strength legs matchings edgeProd null_dot)
open Duration (direction)

/-- Single-copy words as limits of the matching sums on the dyadic tori. -/
theorem tendsto_wire (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (w : Fin n → Fin N → ℂ) (x : Fin n → Site) {r : Fin n → Fin n → ℝ}
    (hr : ∀ k l, w k ⬝ᵥ w l = (r k l : ℂ)) :
    Tendsto (fun m => wire Prod.fst (torusTarget (dyadicProjection m)) (strength h m) i j
      r (fun k => dyadicProjection m (x k)) Finset.univ) atTop
      (𝓝 (∫ σ, ∏ k, look (w k) (x k) σ ∂ν.toMeasure).re) := by
  have h1 := (Complex.continuous_re.tendsto _).comp
    (Circle.tendsto_turn h (Circle.continuous_looks w x Finset.univ ∅))
  simp only [Finset.prod_empty,mul_one] at h1
  refine h1.congr fun m => ?_
  have h2 := Circle.turn_word β m w x Finset.univ ∅
  rw [show legs w (fun k => dyadicProjection m (x k)) ∅ = 1 from rfl,mul_one,
    Circle.mom_legs hij (strength h m) hr] at h2
  simp only [Finset.prod_empty,mul_one] at h2
  rw [Function.comp_apply,h2,Complex.ofReal_re]

theorem edgeProd_two {σ : Equiv.Perm (Fin 2)} (hσ : σ ∈ matchings Finset.univ)
    (r : Fin 2 → Fin 2 → ℝ) : edgeProd r σ = r 0 1 := by
  have h0 : σ 0 = 1 := by
    have := ((Circle.mem_matchings.mp hσ).2 0).mpr (Finset.mem_univ 0)
    omega
  have h1 : σ 1 = 0 := by rw [← h0,(Circle.mem_matchings.mp hσ).1]
  have he : (Finset.univ.filter fun k => k < σ k) = {0} := by
    ext k
    fin_cases k <;> simp [h0,h1]
  rw [edgeProd,he,Finset.prod_singleton,h0]

theorem look_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (f g : Fin N → ℝ) (x y : Site) :
    (∫ σ, look (Circle.null i f) x σ * look (Circle.null i g) y σ ∂ν.toMeasure).re =
      skew i f g / 2 * charge i j 1 ν (y-x) := by
  let t (F : Fin 2 → Fin N → ℝ) := tendsto_wire h hij (fun k => Circle.null i (F k)) ![x,y]
    (fun k l => null_dot i (F k) (F l))
  let G := ![direction j true,direction j false]
  have h1 := t ![f,g]
  have h2 := t G
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h1
  have h3 : (∫ σ, ∏ k, look (Circle.null i (G k)) (![x,y] k) σ ∂ν.toMeasure).re =
      charge i j 1 ν (y-x) := by
    rw [← Growth.table_pair h.stationary]
    simp only [G,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Duration.look_direction hij,
      signed,ite_true,Bool.false_eq_true,ite_false,Growth.table,Growth.labels,Multiset.map_singleton,
      Multiset.prod_singleton]
  rw [h3] at h2
  refine tendsto_nhds_unique h1 ((h2.const_mul (skew i f g / 2)).congr fun m => ?_)
  rw [wire,wire,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [edgeProd_two hσ,edgeProd_two hσ]
  simp only [G,Matrix.cons_val_zero,Matrix.cons_val_one,
    Duration.skew_direction hij (by decide : true ≠ false)]
  ring

theorem mean_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (R : ℕ) (f g : Fin N → ℝ) (x y : Site) :
    mean i j ν R [leg f x,leg g y] =
      skew i f g * (charge i j 1 ν (y-x) / axial i j ν R) := by
  have h1 : (√(axial i j ν R) / √2) * (√(axial i j ν R) / √2) = axial i j ν R / 2 := by
    rw [div_mul_div_comm,Real.mul_self_sqrt (Growth.axial_pos h hij R).le,
      Real.mul_self_sqrt zero_le_two]
  simp only [mean,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    leg,Label.value,Bool.false_eq_true,ite_false,div_mul_div_comm,← Complex.ofReal_mul,h1]
  rw [integral_div,Complex.div_ofReal_re,look_pair h hij]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
