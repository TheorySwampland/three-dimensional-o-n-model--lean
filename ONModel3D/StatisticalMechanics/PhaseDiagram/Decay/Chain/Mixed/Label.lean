module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Even

/-! Single-site words in several planes, with a common distinguished real axis. The
direction of a magnetic label may be in the closed unit ball. Double labels have unit
direction, so their quadratic forms are traceless. -/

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

/-- A site and a direction, with a second copy of the direction for a tensor. -/
structure Label (N : ℕ+) where
  twice : Bool
  dir : Fin N → ℝ
  site : Site

/-- Admissibility of the direction of a single label. -/
def Label.Good (i : Fin N) (d : Label N) : Prop :=
  (∑ a ∈ Finset.univ.erase i, d.dir a ^ 2 ≤ 1) ∧
    (d.twice = true → ∑ a ∈ Finset.univ.erase i, d.dir a ^ 2 = 1)

/-- A valid word of separated sites. -/
structure Table (i : Fin N) (κ L : ℝ) (R : ℕ) (W : List (Label N)) : Prop where
  good : ∀ d ∈ W, d.Good i
  size : ∀ d ∈ W, ‖d.site‖ ≤ L * R
  gap : W.Pairwise fun d e => κ * R ≤ dist d.site e.site

/-- Single-site normalization. -/
def Label.value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (d : Label N) (σ : SpinConfiguration N) : ℂ :=
  let z := look (Circle.null i d.dir) d.site σ
  if d.twice then z ^ 2 / (double i j ν R : ℂ)
  else z / ((√(axial i j ν R) / √2 : ℝ) : ℂ)

def value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (W : List (Label N))
    (σ : SpinConfiguration N) : ℂ := (W.map fun d => d.value i j ν R σ).prod

def mean (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (W : List (Label N)) : ℝ :=
  (∫ σ, value i j ν R W σ ∂ν.toMeasure).re

/-- The doubled positions. -/
def doubled (W : List (Label N)) : Finset (Fin W.length) :=
  Finset.univ.filter fun k => (W.get k).twice

variable {R : ℕ} {s : Bool} {f : Fin N → ℝ} {x : Site} {d : Label N} {W V : List (Label N)}

theorem value_cons (d : Label N) (W : List (Label N)) (σ : SpinConfiguration N) :
    value i j ν R (d :: W) σ = d.value i j ν R σ * value i j ν R W σ := by simp [value]

theorem value_append (V W : List (Label N)) (σ : SpinConfiguration N) :
    value i j ν R (V ++ W) σ = value i j ν R V σ * value i j ν R W σ := by simp [value]

theorem value_perm (hp : V.Perm W) (σ : SpinConfiguration N) :
    value i j ν R V σ = value i j ν R W σ := (hp.map _).prod_eq

theorem mean_perm (hp : V.Perm W) : mean i j ν R V = mean i j ν R W := by
  rw [mean,mean,funext (value_perm (i := i) (j := j) (ν := ν) (R := R) hp)]

theorem Label.continuous (d : Label N) : Continuous (d.value i j ν R) := by
  have h := Circle.continuous_look (Circle.null i d.dir) d.site
  unfold Label.value
  split_ifs
  · exact (h.pow _).div_const _
  · exact h.div_const _

theorem continuous_value (W : List (Label N)) : Continuous (value i j ν R W) := by
  induction W with
  | nil => exact continuous_const
  | cons d W ih =>
    simp only [funext (value_cons (i := i) (j := j) (ν := ν) (R := R) d W)]
    exact d.continuous.mul ih

theorem value_congr {σ τ : SpinConfiguration N} (h : ∀ d ∈ W, σ d.site = τ d.site) :
    value i j ν R W σ = value i j ν R W τ := by
  refine congrArg List.prod (List.map_congr_left fun d hd => ?_)
  simp only [Label.value,look,h d hd]

/-- Transport a label in space. -/
def Label.push (θ : Site → Site) (d : Label N) : Label N := {d with site := θ d.site}

/-- Conjugation changes the sign of the transverse direction. -/
def Label.flip (d : Label N) : Label N := {d with dir := -d.dir}

theorem Label.Good.flip (hd : d.Good i) : d.flip.Good i := by
  simpa only [Label.Good,Label.flip,Pi.neg_apply,neg_sq] using hd

theorem value_push (θ : Site → Site) (W : List (Label N)) (σ : SpinConfiguration N) :
    value i j ν R (W.map (Label.push θ)) σ = value i j ν R W (σ ∘ θ) := by
  rw [value,List.map_map]
  rfl

theorem look_neg (i : Fin N) (f : Fin N → ℝ) (x : Site) (σ : SpinConfiguration N) :
    look (Circle.null i (-f)) x σ = conj (look (Circle.null i f) x σ) := by
  rw [look,look,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = i <;> simp [Circle.null,ha]

theorem value_flip (W : List (Label N)) (σ : SpinConfiguration N) :
    value i j ν R (W.map Label.flip) σ = conj (value i j ν R W σ) := by
  simp only [value,List.map_map,map_list_prod]
  refine congrArg List.prod (List.map_congr_left fun d _ => ?_)
  simp only [Function.comp_apply,Label.value,Label.flip,look_neg]
  split_ifs <;> simp

/-- The doubled count in list notation. -/
theorem doubled_card (W : List (Label N)) :
    (doubled W).card = (W.map fun d => if d.twice then 1 else (0:ℕ)).sum := by
  conv_rhs => rw [← List.ofFn_get W,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,Finset.sum_boole,Nat.cast_id,doubled]

theorem value_prod (W : List (Label N)) (σ : SpinConfiguration N) :
    value i j ν R W σ = ∏ k, (W.get k).value i j ν R σ := by
  rw [value]
  conv_lhs => rw [← List.ofFn_get W,List.map_ofFn,List.prod_ofFn]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
