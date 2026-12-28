module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Cut

/-! Exact factorization on the cut graph for arbitrary continuous
observations of two components, including functions which need not
factor into a product of single-component tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open MeasureTheory hiding average
open Stress.Fixed.Shell.Joint
open Stress.Fixed.Shell.Delete (cut cut_weight)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {I : Type} [Fintype I] [DecidableEq I] {S T : Finset I} {U V W : Table I}

theorem split (hd : Disjoint S T) (hw : Continuous W) (hv : Continuous V)
    (he : ∀ z, U z = W z * V z) (hW : Reads W S) (hV : Reads V T)
    {G : (I → Circle) → (I → Circle) → ℝ} (hc : Continuous (fun z => G z z))
    (h₁ : ∀ w, Reads (fun z => G z w) S) (h₂ : ∀ z, Reads (G z) T) :
    average U (fun z => G z z) = average W (fun z => average V (G z)) := by
  have hp (z) : pinned S (fun w => G w w * V w) z = ∫ w, G z w * V w ∂XY.product I := by
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hs (i : I) (hi : i ∈ S) : fixAngles S z w i = z i := ite_eq_left hi
    have ht (i : I) (hi : i ∈ T) : fixAngles S z w i = w i :=
      ite_eq_right (Finset.disjoint_left.mp hd.symm hi)
    exact congrArg₂ (· * ·) ((h₁ _ _ _ hs).trans (h₂ z _ _ ht)) (hV _ _ ht)
  have hi := integral_pinned S (hc.fun_mul hv) hw hW
  simp only [hp] at hi
  unfold average
  simp only [he, integral_independent hd hw hv hW hV]
  simp only [div_mul_eq_mul_div, integral_div, div_div,
    mul_comm (∫ z, V z ∂XY.product I)]
  rw [← show (∫ z, W z * (G z z * V z) ∂XY.product I) =
      (∫ z, G z z * (W z * V z) ∂XY.product I) by simp only [mul_left_comm (W _) (G _ _)]]
  rw [← hi]
  simp only [mul_comm (W _)]

variable {Ω D : Finset Site}

theorem cut_factor (o : ↥Ω) (hD : D ⊆ Ω) (β : ℝ) (z : ↥Ω → Circle) :
    Tube.weight β o (internalBonds Ω \ cut D) z =
    induced β o D z * induced β o (Ω \ D) z := by
  have he : internalBonds Ω \ incidentBonds D = internalBonds (Ω \ D) := by
    ext e
    simp only [Finset.mem_sdiff, mem_incident, mem_internal]
    tauto
  rw [cut_weight (internal_mono hD), he, Tube.weight_internal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
