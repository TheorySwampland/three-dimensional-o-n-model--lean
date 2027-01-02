module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Derivative

/-! The insertion in the covariance is linear over real power series before truncating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer

open Reference Finset PowerSeries WordJet
open Selection.Path Selection.Path.Series
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {X I A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] [Fintype A]
    (b : Module.Basis I ℝ X) {R : FormalMultilinearSeries ℝ X X}
    {p : X → Direction}
    {U V : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {S : Finset Site}

omit [FiniteDimensional ℝ X] in
theorem factor (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ) (x : X)
    (g : (↥S → A) → Direction) (a : Direction) :
    Lag.read U s j x (fun z => a * g z) = a * Lag.read U s j x g := by
  rw [Lag.read,Lag.read,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

def covariance (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (f : (↥S → A) → ℝ) (x : X) : ((↥S → A) → Direction) →ₗ[Direction] Direction where
  toFun := pair (Lag.read U s j x) f
  map_add' v w := by
    simp only [pair,Lag.read,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  map_smul' a v := by
    simp only [pair,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    have he : Lag.read U s j x (a • v) = a * Lag.read U s j x v := factor U s j x v a
    rw [factor,he]
    ring

theorem pull_pair (h : Lag.Panel.Same R U V s j) (hR : R 0 = 0)
    (v : I → X → (↥S → A) → Direction)
    (hv : ∀ i a, Arm.Graded (fun z => v i z a)) (f : (↥S → A) → ℝ) (x y : X) :
    Lag.pull b R (fun i z => pair (Lag.read V s j z) f (v i z)) x y =
      pair (Lag.read U s j x) f (fun a => Lag.pull b R (fun i z => v i z a) x y) := by
  let g (i : I) (a : ↥S → A) := Lag.replace R (fun z => v i z a) x
  let d (i : I) := Profile.ray (Lag.component b R i y) x
  have he : (fun a => Lag.pull b R (fun i z => v i z a) x y) = ∑ i, d i • g i := by
    funext a
    simp only [Lag.pull,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  change _ = covariance U s j f x _
  rw [map_sum,Lag.pull]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm (d i)]
  exact congrArg (· * d i) (h.pair hR (hv i) f x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
