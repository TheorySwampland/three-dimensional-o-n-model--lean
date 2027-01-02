module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Compose

/-! Take the right derivative only once for the complete signed panel. This identity keeps the same measured coordinate change for every occurrence of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset PowerSeries WordJet Reference
open scoped Classical

variable {X A I : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {R : FormalMultilinearSeries ℝ X X}
    {U V : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {S : Finset Site}

variable (b : Module.Basis I ℝ X) (m : Fin 2 → A → ℝ) (w : List Signal.Mark)

theorem Same.pull (h : Same R U V s j) (hR : R 0 = 0)
    (f : I → X → (↥(box (j^2)) → A) → Direction)
    (hf : ∀ i a, Arm.Graded (fun z => f i z a)) (x y : X) :
    Lag.pull b R (fun i z => Lag.signed m V s j w z (f i z)) x y =
      Lag.signed m U s j w x (fun a => Lag.pull b R (fun i z => f i z a) x y) := by
  let g (i : I) (a : ↥(box (j^2)) → A) := replace R (fun z => f i z a) x
  let d (i : I) := Profile.ray (component b R i y) x
  have he : (fun a => Lag.pull b R (fun i z => f i z a) x y) = ∑ i, d i • g i := by
    funext a
    simp only [Lag.pull,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he,map_sum,Lag.pull]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm (d i)]
  exact congrArg (· * d i) (h.signed hR m w (hf i) x)

theorem Same.chain (h : Same R U V s j) (hR : R 0 = 0)
    (f : I → X → (↥(box (j^2)) → A) → Direction)
    (hf : ∀ i a, Arm.Graded (fun z => f i z a))
    {T : FormalMultilinearSeries ℝ X X} (hT : T 0 = 0) (x y : X) :
    Lag.pull b T (fun i z => Lag.signed m U s j w z
      (fun a => Lag.pull b R (fun i z => f i z a) z (b i))) x y =
      Lag.pull b (R.comp T) (fun i z => Lag.signed m V s j w z (f i z)) x y := by
  simp_rw [← h.pull b m w hR f hf]
  exact pull_chain b hT R _ x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
