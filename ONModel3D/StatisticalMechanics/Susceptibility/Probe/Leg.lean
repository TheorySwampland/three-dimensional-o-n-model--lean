module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Shear
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Positive and negative charges as null directions for the transverse Lee–Yang cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open LayerBridge.Capacity (mean_add mean_const_mul mean_const)
open PhaseDiagram.Decay.Product
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags continuous_tags)

variable {N : ℕ+} {V : Type} [Fintype V] {i j : Fin N} {H : (V → Spin N) → ℝ}

/-- An insertion without the first order modifications. -/
def moment (H : (V → Spin N) → ℝ) (j : Fin N) (k : List (Axis V N → ℝ)) :=
  mean H fun σ => (tags j k σ).re

theorem moment_nil (hH : Continuous H) (j : Fin N) : moment H j [] = 1 := by
  simpa [moment, tags] using mean_const hH 1

theorem sheared_nil (H : (V → Spin N) → ℝ) (j : Fin N) (k : List (Axis V N → ℝ)) :
    sheared H j [] k = moment H j k := by simp [sheared, slopes, moment]

theorem sheared_cons (hH : Continuous H) (j : Fin N) (t : ℝ) (u : Axis V N → ℝ)
    (l : List (ℝ × (Axis V N → ℝ))) (k : List (Axis V N → ℝ)) :
    sheared H j ((t, u) :: l) k = sheared H j l k + t * sheared H j l (u :: k) := by
  have hc (k) : Continuous fun σ => (slopes j l σ * tags j k σ).re :=
    Complex.continuous_re.comp ((continuous_slopes j l).mul (continuous_tags j k))
  rw [sheared, sheared, sheared, ← mean_const_mul,
    ← mean_add _ (hc k) ((hc (u :: k)).const_mul t) hH]
  refine congrArg _ (funext fun σ => ?_)
  rw [← Complex.re_ofReal_mul, ← Complex.add_re]
  congr 1
  simp only [slopes, tags, List.map_cons, List.prod_cons]
  ring

theorem sheared_one (hH : Continuous H) (j : Fin N) (t : ℝ) (u : Axis V N → ℝ)
    (k : List (Axis V N → ℝ)) :
    sheared H j [(t, u)] k = moment H j k + t * moment H j (u :: k) := by
  rw [sheared_cons hH, sheared_nil, sheared_nil]

variable [DecidableEq V]

/-- The signal of this direction is the negative of a positive charge. -/
def leg (i j : Fin N) (x : V) : Axis V N → ℝ :=
  beam (Pi.single x 1) j + (-1 : ℝ) • beam (Pi.single x 1) i

/-- The signal of this direction is a negative charge. -/
def mate (i j : Fin N) (x : V) : Axis V N → ℝ :=
  beam (Pi.single x 1) j + (1 : ℝ) • beam (Pi.single x 1) i

omit [Fintype V] in
theorem leg_causal (hij : i ≠ j) (x : V) : leg i j x ∈ causal V j :=
  causal_beam (fun y => by rw [Pi.single_apply]; split <;> simp) hij.symm (by simp)

omit [Fintype V] in
theorem mate_causal (hij : i ≠ j) (x : V) : mate i j x ∈ causal V j :=
  causal_beam (fun y => by rw [Pi.single_apply]; split <;> simp) hij.symm (by simp)

theorem signal_leg (hij : i ≠ j) (x : V) (σ : V → Spin N) :
    signal j (leg i j x) σ = -(((σ x).val i : ℂ) + Complex.I * (σ x).val j) := by
  rw [leg, signal_signed hij.symm, projection_single, projection_single]
  push_cast
  ring

theorem signal_mate (hij : i ≠ j) (x : V) (σ : V → Spin N) :
    signal j (mate i j x) σ = ((σ x).val i : ℂ) - Complex.I * (σ x).val j := by
  rw [mate, signal_signed hij.symm, projection_single, projection_single, one_mul]

theorem moment_leg (hij : i ≠ j) (H : (V → Spin N) → ℝ) (l : List V) :
    moment H j (l.map (leg i j)) = (-1 : ℝ)^l.length * mean H (charge i j l) := by
  rw [moment, ← mean_const_mul]
  refine congrArg _ (funext fun σ => ?_)
  rw [charge, ← Complex.re_ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  congr 1
  induction l with
  | nil => simp [tags]
  | cons x l ih =>
    rw [List.map_cons, show tags j (leg i j x :: l.map (leg i j)) σ =
        signal j (leg i j x) σ * tags j (l.map (leg i j)) σ from rfl,
      ih, signal_leg hij, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
