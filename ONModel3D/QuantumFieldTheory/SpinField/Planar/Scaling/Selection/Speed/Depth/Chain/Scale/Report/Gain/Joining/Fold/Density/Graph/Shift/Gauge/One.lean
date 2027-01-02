module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Through

/-! Represent each unit change by a one-dimensional operator, so its inverse uses the same two-sided argument as a Gram inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gauge

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Move PowerSeries WordJet
open Track (Through)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {D H : ℤ → Family ℕ X ℝ} {P Q : Family ℕ X ℝ} {c d : ℝ}

local notation "Op" => (Unit → ℝ) →L[ℝ] Unit → ℝ

local instance : DecidableEq Unit := Classical.decEq _

def scalar : ℝ →L[ℝ] Op :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Op)

theorem scalar_apply (c : ℝ) (x : Unit → ℝ) (i : Unit) :
    scalar c x i = c * x i := rfl

theorem scalar_mul (c d : ℝ) : scalar c * scalar d = scalar (c*d) := by
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  change c * (d * x i) = c*d*x i
  exact (mul_assoc ..).symm

theorem scalar_one : scalar 1 = 1 := by
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  exact one_mul (x i)

theorem scalar_unit (hd : d ≠ 0) : IsUnit (scalar d) :=
  ⟨⟨scalar d,scalar d⁻¹,by rw [scalar_mul,mul_inv_cancel₀ hd,scalar_one],
    by rw [scalar_mul,inv_mul_cancel₀ hd,scalar_one]⟩,rfl⟩

theorem scalar_inverse (hd : d ≠ 0) : (scalar d)⁻¹ʳ = scalar d⁻¹ := by
  exact left_inv_eq_right_inv (_root_.Ring.inverse_mul_cancel _ (scalar_unit hd))
    (by rw [scalar_mul,mul_inv_cancel₀ hd,scalar_one])

theorem read_scalar (c : ℝ) : Flow.entry () () (scalar c) = c := by
  rw [Flow.entry_apply,scalar_apply,Pi.single_eq_same,mul_one]

theorem division (c : ℝ) (hd : d ≠ 0) :
    Flow.entry () () ((scalar c).comp (scalar d)⁻¹ʳ) = c / d := by
  change Flow.entry () () (scalar c * (scalar d)⁻¹ʳ) = _
  rw [scalar_inverse hd,scalar_mul,read_scalar,div_eq_mul_inv]

def atom (f : Direction) : Matrix Unit Unit Direction := Matrix.of fun _ _ => f

theorem through_scalar (P : Family ℕ X ℝ) (s n : ℕ) (x : X) (f : Direction)
    (h : ∀ i ≤ n, P s i (fun _ => x) = coeff i f) :
    Through n (Track.matrix (Move.read scalar P) s x) (atom f) := by
  intro i hi r j
  cases r
  cases j
  rw [Track.element]
  exact (read_scalar _).trans (h i hi)

theorem through_ratio {A B C : Matrix Unit Unit Direction} {n : ℕ} {f g : Direction}
    (hf : Through n A (atom f)) (hg : Through n B (atom g))
    (h : C * B = 1) : Through n (A*C) (atom (f*g⁻¹)) := by
  have he : C () () * B () () = 1 := by
    simpa only [Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply,ite_true]
      using congrArg (fun M => M () ()) h
  have hu : constantCoeff g ≠ 0 := by
    have h₀ : constantCoeff (B () ()) = constantCoeff g := by
      simpa only [coeff_zero_eq_constantCoeff,atom,Matrix.of_apply] using hg 0 (Nat.zero_le _) () ()
    have h' := congrArg constantCoeff he
    rw [map_mul,h₀,map_one] at h'
    exact fun he => by rw [he,mul_zero] at h'; exact zero_ne_one h'
  have h₁ : atom g * atom (g⁻¹) = 1 := by
    ext i j : 1
    cases i
    cases j
    rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply,ite_eq_left rfl]
    exact PowerSeries.mul_inv_cancel _ hu
  have h₂ : atom f * atom (g⁻¹) = atom (f*g⁻¹) := by
    ext i j : 1
    rw [Matrix.mul_apply,Fintype.sum_unique]
    rfl
  rw [← h₂]
  exact hf.mul (hg.inverse h h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gauge
end
