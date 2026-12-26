module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Real
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Hoelder

/-! A row of null vectors and their rank-one squares, represented by
the general complex windows in `Chain.Paint`. -/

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

/-- A single projected magnetic or tensor window. -/
def shade (i : Fin N) (b : Bool) (f : Fin N → ℝ) (φ : Space → ℝ) : Paint N :=
  let z := Circle.null i f
  if b then .tensor (Matrix.vecMulVec z z) φ else .leg z φ

def palette (i : Fin N) (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ)
    (k : Fin n) := shade i (b k) (g k) (w k)

def paintRow (i : Fin N) (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) :=
  (List.finRange n).map (palette i b g w)

def paintTail (i : Fin N) (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ)
    (k : Fin n) := ((List.finRange n).erase k).map (palette i b g w)

def painted (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (W : List (Paint N)) (σ : SpinConfiguration N) :=
  (W.map fun d => d.value i j ν L R σ).prod

theorem painted_cons (d : Paint N) (W : List (Paint N)) (σ : SpinConfiguration N) :
    painted i j ν L R (d :: W) σ = d.value i j ν L R σ * painted i j ν L R W σ := by
  simp [painted]

theorem painted_append (U V : List (Paint N)) (σ : SpinConfiguration N) :
    painted i j ν L R (U ++ V) σ = painted i j ν L R U σ * painted i j ν L R V σ := by
  simp [painted]

theorem continuous_painted (W : List (Paint N)) : Continuous (painted i j ν L R W) := by
  induction W with
  | nil => exact continuous_const
  | cons d W ih =>
    simp only [funext (painted_cons (i := i) (j := j) (ν := ν) (L := L) (R := R) d W)]
    exact (continuous_paint L R d).mul ih

theorem shade_window (i : Fin N) (b : Bool) (f : Fin N → ℝ) (φ : Space → ℝ) :
    (shade i b f φ).window = φ := by cases b <;> rfl

theorem shade_pure {f : Fin N → ℝ} {d : Bool} (φ : Space → ℝ)
    (hf : d = true → ∑ c ∈ Finset.univ.erase i, f c ^ 2 = 1) :
    (shade i d f φ).Pure := by
  cases d
  · trivial
  · refine ⟨?_,?_⟩
    · ext a b
      exact mul_comm _ _
    · rw [Matrix.trace_vecMulVec,Circle.null_dot,skew_unit (hf rfl),Complex.ofReal_zero]

theorem spin_square (z : Fin N → ℂ) (φ : Space → ℝ) (x : Site) (σ : SpinConfiguration N) :
    (Paint.tensor (Matrix.vecMulVec z z) φ).spin (σ x) = look z x σ ^ 2 := by
  simp only [Paint.spin,Matrix.vecMulVec_apply,look,sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

theorem shade_value (b : Bool) (f : Fin N → ℝ) (φ : Space → ℝ) (σ : SpinConfiguration N) :
    (shade i b f φ).value i j ν L R σ =
      ∑ x ∈ box (L*R), ((φ (point R x) / (R:ℝ)^3 : ℝ) : ℂ) *
        (Label.mk b f x).value i j ν R σ := by
  rw [Paint.value,sample_sum _ (fun _ => by simp),shade_window,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases b
  · rw [mul_div_assoc]
    rfl
  · simp only [shade,ite_true,spin_square,Paint.unit,Label.value,mul_div_assoc]

theorem leg_wave (f : Fin N → ℝ) (φ : Space → ℝ) (σ : SpinConfiguration N) :
    (Paint.leg (Circle.null i f) φ).value i j ν L R σ = wave i j ν R f (sample R L φ) σ := by
  change (shade i false f φ).value i j ν L R σ =
    (sample R L φ).sum (fun x c => (c : ℂ) * (leg f x).value i j ν R σ)
  rw [shade_value,sample_sum _ (fun _ => by simp)]
  rfl

theorem paintRow_value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) (σ : SpinConfiguration N) :
    painted i j ν L R (paintRow i b g w) σ = ∑ x ∈ tables L R (Fin n),
      (weights w R x : ℂ) * value i j ν R (row b g x) σ := by
  rw [paintRow,← List.ofFn_eq_map,painted,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,palette,shade_value,Finset.prod_univ_sum,tables]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib,weights,Complex.ofReal_prod,value,row,List.map_ofFn,List.prod_ofFn]
  rfl

theorem Context.paint_first (H : Context i j β ν) (L R : ℕ) (f : Fin N → ℝ) (φ : Space → ℝ)
    (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) :
    paint i j ν L R (.leg (Circle.null i f) φ :: paintRow i b g w) =
      (average L R w (fun x => probe i j ν R f (row b g x) (sample R L φ)) : ℂ) := by
  let W := wave i j ν R f (sample R L φ)
  have hi (x : Fin n → Site) : Integrable
      (fun σ => (weights w R x : ℂ) * (W σ * value i j ν R (row b g x) σ)) ν.toMeasure :=
    (continuous_const.mul ((continuous_wave _ _ _ _ _ _).mul
      (continuous_value _))).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ σ, painted i j ν L R _ σ ∂ν.toMeasure) = _
  simp only [painted_cons,leg_wave,paintRow_value,Finset.mul_sum,mul_left_comm
    (wave i j ν R f (sample R L φ) _),average,Complex.ofReal_sum]
  rw [integral_finsetSum _ fun x _ => hi x]
  exact Finset.sum_congr rfl fun x _ =>
    by rw [integral_const_mul,H.integral_wave,Complex.ofReal_mul]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
