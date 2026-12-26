module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Plane

/-! Read a word in any one transverse direction in the original plane.
The factor `√2` per ordinary label accounts for the change of units. -/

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
  {n R : ℕ} {g : Fin N → ℝ}

open Duration (direction)

def orient (g : Fin N → ℝ) (s : Bool) := if s then g else -g

def tint (g : Fin N → ℝ) (d : Bool × Bool × Site) : Label N :=
  ⟨d.1,orient g d.2.1,d.2.2⟩

def factor (W : List (Bool × Bool × Site)) : ℝ :=
  (W.map fun d => if d.1 then 1 else √2).prod

theorem ratio_orient (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (s t : Bool) :
    ratio i (orient g s) (orient g t) = if s = t then 0 else 1 := by
  cases s <;> cases t <;> simp [orient,ratio_neg,ratio_left,ratio_self hg]

theorem orient_direction (j : Fin N) (s : Bool) :
    orient (direction j true) s = direction j s := by
  cases s
  · ext a
    by_cases ha : a = j
    · simp [orient,direction,ha]
    · simp [orient,direction,Pi.single_eq_of_ne ha]
  · rfl

theorem tint_row (g : Fin N → ℝ) (W : List (Bool × Bool × Site)) :
    W.map (tint g) = row (fun k => (W.get k).1) (fun k => orient g (W.get k).2.1)
        (fun k => (W.get k).2.2) := by
  conv_lhs => rw [← List.ofFn_get W,List.map_ofFn]
  rfl

theorem Context.tint_axis (H : Context i j β ν)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (W : List (Bool × Bool × Site)) :
    mean i j ν R (W.map (tint g)) = mean i j ν R (W.map (tint (direction j true))) := by
  rw [tint_row,tint_row,mean_row,mean_row,Circle.word,Circle.word]
  congr 1
  refine tendsto_nhds_unique (Circle.tendsto_pack H.state H.ne _ _ _ _) <|
    (Circle.tendsto_pack H.state H.ne _ _ _ _).congr fun m => ?_
  have he (s t) : skew i (orient (direction j true) s) (orient (direction j true) t) =
      skew i (orient g s) (orient g t) := by
    exact (div_left_inj₀ two_ne_zero).mp
      ((ratio_orient (Duration.direction_unit H.ne true) s t).trans (ratio_orient hg s t).symm)
  simp only [Circle.tour_pack,he]

theorem tint_direction (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (d : Bool × Bool × Site) (σ : SpinConfiguration N) :
    (tint (direction j true) d).value i j ν R σ =
      ((if d.1 then 1 else √2 : ℝ) : ℂ) * (mark d).value i j ν R σ := by
  rcases d with ⟨b,s,x⟩
  cases b
  · simp [tint,Label.value,mark,Atom.site,Atom.value,orient_direction,Duration.look_direction hij,
      div_eq_mul_inv]
    ring
  · cases s <;> simp [tint,Label.value,mark,Atom.value,orient_direction,Duration.look_direction hij,
      signed]

theorem value_tint (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (W : List (Bool × Bool × Site)) (σ : SpinConfiguration N) :
    value i j ν R (W.map (tint (direction j true))) σ =
      (factor W : ℂ) * Chain.value i j ν R (W.map mark) σ := by
  induction W with
  | nil => simp [value,factor,Chain.value]
  | cons d W ih =>
    simp only [List.map_cons,value_cons,tint_direction hij,ih,Chain.value,factor,List.prod_cons,
      Complex.ofReal_mul]
    ring

theorem Context.mean_tint (H : Context i j β ν)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (W : List (Bool × Bool × Site)) :
    mean i j ν R (W.map (tint g)) = factor W * Chain.mean i j ν R (W.map mark) := by
  rw [H.tint_axis hg]
  simp only [mean,value_tint H.ne,integral_const_mul,Complex.re_ofReal_mul,Chain.mean]

theorem wave_direction (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (s : Bool) (w : Site →₀ ℝ) (σ : SpinConfiguration N) :
    wave i j ν R (direction j s) w σ = (√2 : ℝ) * (Atom.wave s w).value i j ν R σ := by
  cases s <;> simp [wave,leg,Label.value,Atom.value,Finsupp.sum,Duration.look_direction hij,signed,
    div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun x _ => by ring

theorem Context.probe_tint (H : Context i j β ν)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (s : Bool) (w : Site →₀ ℝ)
    (W : List (Bool × Bool × Site)) :
    probe i j ν R (orient g s) (W.map (tint g)) w =
      √2 * factor W * Chain.mean i j ν R (.wave s w :: W.map mark) := by
  have ht : probe i j ν R (orient g s) (W.map (tint g)) w =
      probe i j ν R (orient (direction j true) s) (W.map (tint (direction j true))) w := by
    rw [probe_sum,probe_sum]
    exact Finset.sum_congr rfl fun x _ => congrArg (w x * ·) (H.tint_axis hg ((false,s,x)::W))
  rw [ht,orient_direction,probe_integral]
  simp only [wave_direction H.ne,value_tint H.ne,Chain.mean,Chain.value,List.map_cons,List.prod_cons]
  simp_rw [mul_mul_mul_comm (↑(√2 : ℝ) : ℂ) _ (↑(factor W)),← Complex.ofReal_mul]
  rw [integral_const_mul,Complex.re_ofReal_mul]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
