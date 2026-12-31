module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Control

/-! At the reference point the free-word pairing has the same dual as the physical radial realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical.Interaction (Kernel)
open Mobius.Table (Kit)
open Stress (magneticExtension)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {N : Tuning κ} {K : Kernel 2}
    {Δ : ℝ} {k : Kit κ} {L : Space ℝ →ₗ[ℝ] ℝ}
    {f : (κ → ℝ) →L[ℝ] Stress.Insertion.Radial.Space (magneticExtension K) Δ}
    {g : Stress.Insertion.Radial.Space (magneticExtension K) Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    (h : Agrees L K Δ) (hr : Realization F N K Δ k f g D)

include h hr

theorem Agrees.real_gram : gram F L = (g.comp f).toLinearMap := by
  refine vector_ext fun j => funext fun i => ?_
  rw [gram_entry]
  change row F L i ((1 : Module.End ℝ (Space ℝ)) (column F ℝ j)) =
    Flow.entry i j (g.comp f)
  rw [matrix_entry,← hr.linear.pairing hr.geometry]
  have he := mixture_value K (F.ends.left i) (F.ends.right j)
    (fun p => (F.ends.outer p).product Δ F.ends.unit)
    (fun p => (F.ends.inner p).product Δ F.ends.unit)
  rw [hr.prints.inner,hr.prints.outer] at he
  refine (Finset.sum_congr rfl fun q _ => ?_).trans he.symm
  exact congrArg ((F.ends.left i q.1 * F.ends.right j q.2) * ·)
    (h.initial hr.fit hr.sound q.1 q.2)

theorem Agrees.real_dual (hd : (g.comp f).comp D = 1) (y : κ → ℝ) :
    gram F L (D.toLinearMap y) = y := by
  rw [h.real_gram hr]
  exact DFunLike.congr_fun hd y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
