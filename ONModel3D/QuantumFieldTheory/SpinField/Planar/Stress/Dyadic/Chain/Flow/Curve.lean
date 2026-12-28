module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Total

/-!
# Scalar paths of magnetic signals

The parameter derivative is taken at a fixed hidden state. The local
envelope is part of the family so that the same calculus also applies
away from compact configuration spaces.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


structure Path (ν : ProbabilityMeasure Ω) where
  val : ℝ → Ω → ℝ
  vel : ℝ → Ω → ℝ
  values : Family ν val
  speeds : Family ν vel
  diff : ∀ t ω, HasDerivAt (fun u => val u ω) (vel t ω) t

structure Curve (ν : ProbabilityMeasure Ω) extends Path ν where
  acc : ℝ → Ω → ℝ
  rates : Family ν acc
  next : ∀ t ω, HasDerivAt (fun u => vel u ω) (acc t ω) t

namespace Path

def fixed {X : Ω → ℝ} (hX : Window ν X) : Path ν where
  val _ := X
  vel _ _ := 0
  values := Family.fixed hX
  speeds := Family.fixed (Window.const ν 0)
  diff t ω := hasDerivAt_const t (X ω)

def sub (X Y : Path ν) : Path ν where
  val t ω := X.val t ω - Y.val t ω
  vel t ω := X.vel t ω - Y.vel t ω
  values := X.values.sub Y.values
  speeds := X.speeds.sub Y.speeds
  diff t ω := (X.diff t ω).sub (Y.diff t ω)

def mul (X Y : Path ν) : Path ν where
  val t ω := X.val t ω * Y.val t ω
  vel t ω := X.vel t ω * Y.val t ω + X.val t ω * Y.vel t ω
  values := X.values.mul Y.values
  speeds := (X.speeds.mul Y.values).add (X.values.mul Y.speeds)
  diff t ω := (X.diff t ω).fun_mul (Y.diff t ω)

def sum {I : Type} [Fintype I] (X : I → Path ν) : Path ν where
  val t ω := ∑ i, (X i).val t ω
  vel t ω := ∑ i, (X i).vel t ω
  values := Family.sum (F := fun i => (X i).val) _ fun i _ => (X i).values
  speeds := Family.sum (F := fun i => (X i).vel) _ fun i _ => (X i).speeds
  diff t ω := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (X i).diff t ω

end Path

namespace Curve

def speed (X : Curve ν) : Path ν :=
  ⟨X.vel, X.acc, X.speeds, X.rates, X.next⟩

def fixed {X : Ω → ℝ} (hX : Window ν X) : Curve ν where
  toPath := Path.fixed hX
  acc _ _ := 0
  rates := Family.fixed (Window.const ν 0)
  next t _ := hasDerivAt_const t 0

def sub (X Y : Curve ν) : Curve ν where
  toPath := X.toPath.sub Y.toPath
  acc t ω := X.acc t ω - Y.acc t ω
  rates := X.rates.sub Y.rates
  next t ω := (X.next t ω).sub (Y.next t ω)

def mul (X Y : Curve ν) : Curve ν where
  toPath := X.toPath.mul Y.toPath
  acc t ω := (X.acc t ω * Y.val t ω + X.vel t ω * Y.vel t ω) +
    (X.vel t ω * Y.vel t ω + X.val t ω * Y.acc t ω)
  rates := ((X.rates.mul Y.values).add (X.speeds.mul Y.speeds)).add
    ((X.speeds.mul Y.speeds).add (X.values.mul Y.rates))
  next t ω := ((X.next t ω).fun_mul (Y.diff t ω)).add ((X.diff t ω).fun_mul (Y.next t ω))

def sum {I : Type} [Fintype I] (X : I → Curve ν) : Curve ν where
  toPath := Path.sum fun i => (X i).toPath
  acc t ω := ∑ i, (X i).acc t ω
  rates := Family.sum (F := fun i => (X i).acc) _ fun i _ => (X i).rates
  next t ω := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (X i).next t ω

end Curve

variable {I : Type} [Fintype I]

def table (S : I → Curve ν) (t : ℝ) (i : I) : Ω → ℝ := (S i).val t

def slope (S : I → Curve ν) (t : ℝ) (i : I) : Ω → ℝ := (S i).vel t

def scorePath (S : I → Curve ν) (y : I → ℝ) : Path ν :=
  Path.sum fun i => ((Path.fixed (Window.const ν (y i))).sub (S i).toPath).mul (S i).speed

def drive (S V : I → Curve ν) (y : I → ℝ) : Curve ν :=
  Curve.sum fun i => ((Curve.fixed (Window.const ν (y i))).sub (S i)).mul (V i)

theorem score_val (S : I → Curve ν) (y : I → ℝ) (t : ℝ) :
    (scorePath S y).val t = totalScore (table S t) (slope S t) y := rfl

theorem drive_val (S V : I → Curve ν) (y : I → ℝ) (t : ℝ) :
    (drive S V y).val t = totalScore (table S t) (table V t) y := rfl

theorem drive_vel (S V : I → Curve ν) (y : I → ℝ) (t : ℝ) (ω : Ω) :
    (drive S V y).vel t ω =
      (∑ i, (y i - (S i).val t ω) * (V i).vel t ω) -
        (∑ i, (S i).vel t ω * (V i).val t ω) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (0 - (S i).vel t ω) * (V i).val t ω +
    (y i - (S i).val t ω) * (V i).vel t ω = _
  ring

def average (S : I → Curve ν) (y : I → ℝ) (X : Path ν) (t : ℝ) : ℝ :=
  posterior ν (table S t) y (X.val t)

theorem average_derivative (S : I → Curve ν) (y : I → ℝ) (X : Path ν) (t : ℝ) :
    HasDerivAt (average S y X)
      (posterior ν (table S t) y (X.vel t) +
        (average S y (X.mul (scorePath S y)) t -
          average S y X t * average S y (scorePath S y) t)) t :=
  hasDerivAt_posterior (S := table S) (V := slope S) (fun i => (S i).values)
    (fun i => (S i).speeds) X.values X.speeds (fun u i => (S i).diff u) X.diff y t

theorem log_derivative (S : I × Fin 2 → Curve ν) (y : I × Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun u => Real.log (marginal ν (table S u) y))
      (average S y (scorePath S y) t) t :=
  hasDerivAt_log_marginal (A := table S) (D := slope S) (fun i => (S i).values)
    (fun i => (S i).speeds) (fun u i => (S i).diff u) y t

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
