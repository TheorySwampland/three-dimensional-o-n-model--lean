module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price
import Mathlib.Tactic.Ring

/-! Transport a centered covariance on an arbitrary finite support. Both moments retain the identical signed mass under the differentiated change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Finset Filter Reference PowerSeries WordJet
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {A I X : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {T : FormalMultilinearSeries ℝ X X}
    {U V : ℤ → Reference.Expansion ℕ A X} {s j k n : ℕ} {S : Finset Site}
    (b : Module.Basis I ℝ X)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def covariance (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ) (x : X)
    (f : (↥S → A) → ℝ) : ((↥S → A) → Direction) →ₗ[Direction] Direction where
  toFun g := pair (Lag.read U s j x) f g
  map_add' g h := by
    simp only [pair,Lag.read,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  map_smul' c g := by
    simp only [pair,Lag.read,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    have he {α : Type} [Fintype α] (a b : α → Direction) :
        (∑ i, a i * (c*b i)) = c * ∑ i, a i * b i := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp_rw [mul_assoc c]
    rw [he,he]
    ring

theorem covariance_pull (h : Panel.Same T U V s j) (hT : T 0 = 0)
    (f : (↥S → A) → ℝ) (g : I → X → (↥S → A) → Direction)
    (hg : ∀ i a, Arm.Graded (fun z => g i z a)) (x y : X) :
    pair (Lag.read U s j x) f (fun a => pull b T (fun i z => g i z a) x y) =
      pull b T (fun i z => pair (Lag.read V s j z) f (g i z)) x y := by
  let G (i : I) (a : ↥S → A) := replace T (fun z => g i z a) x
  let d (i : I) := Profile.ray (component b T i y) x
  have he : (fun a => pull b T (fun i z => g i z a) x y) = ∑ i, d i • G i := by
    funext a
    simp only [pull,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  change covariance U s j x f _ = _
  rw [he,map_sum,pull]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm (d i)]
  exact congrArg (· * d i) (h.pair hT (hg i) f x).symm

theorem pull_coeff {f g : I → X → Direction}
    (h : ∀ a i, i ≤ k → ∀ z, ‖z‖ ≤ 1 → coeff i (f a z) = coeff i (g a z))
    {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hn : n ≤ k) :
    coeff n (pull b T f x y) = coeff n (pull b T g x y) := by
  have he := Panel.pull_difference b T (n := n) (f := f) (g := g) (le_refl 0)
    (fun a i hi z hz => by rw [h a i (hi.trans hn) z hz,sub_self,abs_zero]) hx hy
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
