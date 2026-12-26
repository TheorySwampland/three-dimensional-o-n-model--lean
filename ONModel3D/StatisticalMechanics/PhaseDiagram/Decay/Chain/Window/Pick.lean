module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Shade

/-! In a product of window sums, single out the contracted index. In the
ordinary case its scalar sum is left in place until the final Riemann limit. -/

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
  {n R L : ℕ} {w : Fin n → Space → ℝ} {b : Fin n → Bool} {g : Fin n → Fin N → ℝ}

open Duration (tables)

theorem product_tail (k : Fin n) (F : Fin n → ℂ) :
    (((List.finRange n).erase k).map F).prod = ∏ l ∈ Finset.univ.erase k, F l := by
  have he : ((List.finRange n).erase k).toFinset = Finset.univ.erase k := by
    ext l
    simp only [List.mem_toFinset,(List.nodup_finRange n).mem_erase_iff,List.mem_finRange,
      Finset.mem_erase,Finset.mem_univ]
  rw [← he,List.prod_toFinset _ ((List.nodup_finRange n).erase k)]

theorem pick_sum (L R : ℕ) (k : Fin n) (A : Site → ℂ) (B : Fin n → Site → ℂ) :
    (∑ x ∈ tables L R (Fin n), A (x k) * ∏ l ∈ Finset.univ.erase k, B l (x l)) =
      (∑ y ∈ box (L*R), A y) * ∏ l ∈ Finset.univ.erase k, ∑ y ∈ box (L*R), B l y := by
  let F (l : Fin n) (y : Site) := if l = k then A y else B l y
  have he (x : Fin n → Site) : ∏ l, F l (x l) =
      A (x k) * ∏ l ∈ Finset.univ.erase k, B l (x l) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),show F k (x k) = A (x k) by simp [F]]
    exact congrArg _ (Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.ne_of_mem_erase hl))
  simp_rw [← he]
  rw [tables,← Finset.prod_univ_sum (fun _ => box (L * R)) F,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [F,ite_true]
  exact congrArg _ (Finset.prod_congr rfl fun l hl =>
    Finset.sum_congr rfl fun _ _ => ite_eq_right (Finset.ne_of_mem_erase hl))

theorem weighted_pick (L R : ℕ) (k : Fin n) (w : Fin n → Space → ℝ)
    (A : Site → ℂ) (B : Fin n → Site → ℂ) :
    (∑ x ∈ tables L R (Fin n), (weights w R x : ℂ) *
      (A (x k) * ∏ l ∈ Finset.univ.erase k, B l (x l))) =
      (∑ y ∈ box (L*R), ((w k (point R y) / (R:ℝ)^3 : ℝ) : ℂ) * A y) *
        ∏ l ∈ Finset.univ.erase k, ∑ y ∈ box (L*R),
          ((w l (point R y) / (R:ℝ)^3 : ℝ) : ℂ) * B l y := by
  rw [← pick_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weights,Complex.ofReal_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    Finset.prod_mul_distrib]
  ring

theorem outRow_value (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site)
    (k : Fin n) (σ : SpinConfiguration N) :
    value i j ν R (outRow b g x k) σ =
      ∏ l ∈ Finset.univ.erase k, (Label.mk (b l) (g l) (x l)).value i j ν R σ := by
  rw [value,outRow,List.map_map,product_tail]
  rfl

theorem paintTail_value (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ)
    (k : Fin n) (σ : SpinConfiguration N) :
    painted i j ν L R (paintTail i b g w k) σ =
      ∏ l ∈ Finset.univ.erase k, ∑ y ∈ box (L*R),
        ((w l (point R y) / (R:ℝ)^3 : ℝ) : ℂ) * (Label.mk (b l) (g l) y).value i j ν R σ := by
  rw [painted,paintTail,List.map_map,product_tail]
  simp only [Function.comp_apply,palette,shade_value]

def traceValue (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (φ : Space → ℝ) (b : Bool) (f : Fin N → ℝ) (ψ : Space → ℝ) (σ : SpinConfiguration N) :=
  if b then (Paint.leg (Circle.null i f) fun x => ψ x * newton φ x).value i j ν L R σ
  else (sampleMass L R (fun x => ψ x * newton φ x) : ℂ)

theorem traceValue_eq (φ : Space → ℝ) (b : Bool) (f : Fin N → ℝ)
    (ψ : Space → ℝ) (σ : SpinConfiguration N) :
    traceValue i j ν L R φ b f ψ σ =
      ∑ y ∈ box (L*R), ((ψ (point R y) / (R:ℝ)^3 : ℝ) : ℂ) *
        ((newton φ (point R y) : ℂ) * value i j ν R (relic b f y) σ) := by
  cases b
  · simp only [traceValue,Bool.false_eq_true,ite_false,sampleMass,Complex.ofReal_sum,relic,value,
      List.map_nil,List.prod_nil,mul_one]
    exact Finset.sum_congr rfl fun y _ => by push_cast; ring
  · change (shade i false f (fun x => ψ x * newton φ x)).value i j ν L R σ = _
    rw [shade_value]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [relic,ite_true,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,leg]
    push_cast
    ring

theorem trace_product (φ : Space → ℝ) (b : Fin n → Bool) (g : Fin n → Fin N → ℝ)
    (w : Fin n → Space → ℝ) (k : Fin n) (σ : SpinConfiguration N) :
    traceValue i j ν L R φ (b k) (g k) (w k) σ * painted i j ν L R (paintTail i b g w k) σ =
      ∑ x ∈ tables L R (Fin n), ((weights w R x * newton φ (point R (x k)) : ℝ) : ℂ) *
        value i j ν R (reduced b g x k) σ := by
  rw [traceValue_eq,paintTail_value,← weighted_pick]
  exact Finset.sum_congr rfl fun x _ => by
    rw [reduced,value_append,outRow_value,Complex.ofReal_mul]
    ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
