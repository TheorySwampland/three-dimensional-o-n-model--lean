module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Ghost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Finite
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit

/-! Visits from the ghost to the origin with background charge already
present between those two vertices. There is one marked open trail for
the entire observation window. All estimates also allow repeated sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split

open NonGaussian StatisticalMechanics
open StatisticalMechanics.Susceptibility
open PhaseDiagram.XY (evaluation fourier)
open Bridge (pairResponse pairResponse_eq pairResponse_comm response_comm response_one)
open Bridge.Switch (background)
open Average.Rotor (relative)

variable {V E : Type} [Fintype V] [Fintype E] (R : Average.Rotor V E)

/-- The ordinary dot product. -/
def pair (x y : V) := R.read (evaluation x / evaluation y)

/-- One ordinary leg and one field leg at an insertion of charge two. -/
def mark (o x : V) := R.read (evaluation o ^ 2 / evaluation x)

/-- Both ordinary legs of the charge-two insertion. -/
def triple (o x y : V) := R.read (evaluation x * evaluation y / evaluation o ^ 2)

/-- The intervening kernel, before division by the magnetization. -/
def between (o x y : V) := R.read (evaluation x / (evaluation o * evaluation y))

theorem triple_eq (o x y : V) :
    pairResponse R.graph 1 (some x) (some y) (some o) = triple R o x y := by
  simp only [pairResponse_eq,Pi.one_apply,Real.sqrt_one,one_mul,Bridge.Graph.weaken_one]
  refine Ghost.read R _ _ fun z => ?_
  change z (some x) * z (some y) / z (some o)^2 =
    (z (some x) / z none * (z (some y) / z none)) / (z (some o) / z none)^2
  rw [div_mul_div_comm, div_pow, sq (z none), div_div_div_cancel_right]

theorem first (o x y : V) :
    R.moment o 1 * triple R o x y ≤ mark R o x * pair R o y + mark R o y * pair R o x := by
  have ht := Bridge.pairResponse_triangle R.graph (q := 1) zero_le_one
    (some x) (some y) none (some o)
  rw [triple_eq,response_comm _ _ none,Ghost.field,
    pairResponse_comm _ _ (some x),pairResponse_comm _ _ (some y),Ghost.leg,Ghost.leg,
    response_comm _ _ (some y),response_comm _ _ (some x),Ghost.ordinary,Ghost.ordinary,
    mul_comm (triple ..)] at ht
  exact ht

theorem between_eq (o x y : V) : fourier R.graph.charge R.graph.coupling
      (evaluation none * evaluation (some x) / (evaluation (some o) * evaluation (some y))) =
      between R o x y := by
    refine Ghost.read R _ _ fun z => ?_
    change z none * z (some x) / (z (some o) * z (some y)) =
      z (some x) / z none / (z (some o) / z none * (z (some y) / z none))
    rw [div_mul_div_comm,div_div_div_comm,← div_div (z none) (z none),div_self',one_div,div_inv_eq_mul,
      mul_div_assoc,mul_comm]

theorem between_le (o x y : V) :
    between R o x y ≤ R.moment o 1 * pair R x y + R.moment y 1 * pair R x o := by
  have ht := Bridge.fourier_four_wick R.graph R.graph.nonneg none (some x) (some o) (some y)
  rw [between_eq,← response_one,← response_one,← response_one,← response_one,
    response_comm _ _ none,response_comm _ _ none,Ghost.field,Ghost.field,
    Ghost.ordinary,Ghost.ordinary] at ht
  exact ht

private def trace (o : V) := background R.graph R.graph.coupling
  (evaluation none / evaluation (some o))

private theorem trace_eq (o : V) (i j : Option V) :
    trace R o i j = fourier R.graph.charge R.graph.coupling
      (evaluation none * evaluation i / (evaluation (some o) * evaluation j)) / R.moment o 1 := by
  rw [trace,background,← response_one _ none,response_comm,Ghost.field,div_mul_eq_mul_div,div_div]

private theorem trace_total (o : V) :
    trace R o none (some o) = R.moment o 2 / R.moment o 1 := by
  rw [trace_eq,← Ghost.double R o,pairResponse_eq]
  simp only [Pi.one_apply,Real.sqrt_one,one_mul,Bridge.Graph.weaken_one,sq]

private theorem trace_start (o x : V) :
    trace R o none (some x) = R.mixed o x / R.moment o 1 := by
  rw [trace_eq,Average.Rotor.mixed,Average.Rotor.read,
    ← PhaseDiagram.XY.Current.fourier_inv _ _ (evaluation o * evaluation x)]
  refine congrArg (· / R.moment o 1) (Ghost.read R _ _ fun z => ?_)
  change z none * z none / (z (some o) * z (some x)) =
    (z (some o) / z none * (z (some x) / z none))⁻¹
  rw [div_mul_div_comm, inv_div]

private theorem trace_end (o y : V) :
    trace R o (some y) (some o) = mark R o y / R.moment o 1 := by
  rw [trace_eq,mark,← Ghost.leg R o y,pairResponse_eq]
  simp only [Pi.one_apply,Real.sqrt_one,one_mul,Bridge.Graph.weaken_one,sq]

private theorem trace_inside (o x y : V) :
    trace R o (some x) (some y) = between R o x y / R.moment o 1 := by
  rw [trace_eq,between_eq]

/-- Count every visit with unit weight. All normalization factors cancel
before the volume is taken to infinity. -/
theorem second [DecidableEq V] (o : V) (hm : 0 < R.moment o 1) (s : Finset V) :
    (∑ x ∈ s, R.mixed o x * mark R o x) ^ 2 ≤
      4 * R.moment o 2 * ∑ x ∈ s, ∑ y ∈ s, R.mixed o x * between R o x y * mark R o y := by
  have hp : 0 < fourier R.graph.charge R.graph.coupling
      (evaluation none / evaluation (some o)) := by
    rw [← response_one,response_comm,Ghost.field]
    exact hm
  have h : Bridge.Window.Weighted (trace R o) none (some o) :=
    Bridge.Window.finite_weighted R.graph R.graph.nonneg _ hp _ _
  let e : V ↪ Option V := ⟨some,fun _ _ he => Option.some.inj he⟩
  have ht := h (s.map e) (fun _ => 1) fun _ _ => zero_le_one
  have he (x : V) : e x = some x := rfl
  simp only [Finset.sum_map,one_mul,he,trace_total,
    trace_start,trace_end] at ht
  simp only [trace_inside] at ht
  simp only [div_mul_div_comm,← Finset.sum_div,div_pow] at ht
  rw [← mul_div_assoc (4 : ℝ),div_mul_div_comm] at ht
  rw [show (R.moment o 1 * R.moment o 1)^2 =
    R.moment o 1 * (R.moment o 1 * R.moment o 1 * R.moment o 1) by ring] at ht
  exact (div_le_div_iff_of_pos_right (by positivity)).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
end
