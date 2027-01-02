module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Array
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity

/-! Recover a homogeneous jet in the table direction and a linear insertion column from finitely many unit tests. Each chosen test can be read on the same finite window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Network Meet Resolve
open Word.Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {l : Filter ℕ} {w : ℕ → ℝ} {γ η C : ℝ}

set_option maxHeartbeats 1450000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1536

open Actual.Jet (basis assemble assemble_scalar)

structure Probe (X D : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (n : ℕ) where
  table : Sampling X n
  column : Sampling D 1

def probe (X D : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] (n : ℕ) : Probe X D n :=
  ⟨(Arm.sampling X n).some,(Arm.sampling D 1).some⟩

namespace Probe

variable (p : Probe X D n)

def entry (i : Fin p.table.n) (j : Fin p.column.n) :
    E →L[ℝ] Coeff X (D →L[ℝ] E) n :=
  (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => X) (D →L[ℝ] E)
    (p.table.restore (Pi.single i 1))).comp
      (StrongDual.smulRightL ℝ D E (continuousMultilinearCurryFin1 ℝ D ℝ
        (p.column.restore (Pi.single j 1))))

def rebuild (f : X → D → E) : Coeff X (D →L[ℝ] E) n :=
  ∑ i, ∑ j, p.entry i j (f (p.table.point i) (p.column.point j))

def evaluate (f : X → D → E) (x : X) (y : D) : E :=
  p.rebuild f (fun _ => x) y

theorem expand (f : X → D → E) (x : X) (y : D) :
    p.evaluate f x y = ∑ i, ∑ j, basis p.table i x • basis p.column j y •
      f (p.table.point i) (p.column.point j) := by
  simp only [evaluate,rebuild,_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rfl

theorem exact_diagonal (A : Coeff X (D →L[ℝ] E) n) (x : X) (y : D) :
    p.evaluate (fun z t => A (fun _ => z) t) x y = A (fun _ => x) y := by
  rw [expand]
  have he (z : X) : ∑ j, basis p.column j y • A (fun _ => z) (p.column.point j) =
      A (fun _ => z) y := by
    conv_rhs => rw [← Actual.Jet.identity p.column y]
    rw [Actual.Jet.assemble,map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  simp_rw [← Finset.smul_sum,he]
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ
    ((∑ i, basis p.table i x • A (fun _ => p.table.point i) y) - A (fun _ => x) y)
  rw [map_sub,map_sum] at hL
  have ht := p.table.diagonal
    ((L.comp (ContinuousLinearMap.apply ℝ E y)).compContinuousMultilinearMap A) x
  rw [← assemble_scalar] at ht
  have hv : (∑ i, basis p.table i x • L (A (fun _ => p.table.point i) y)) =
      L (A (fun _ => x) y) := ht
  simp only [map_smul,hv,sub_self] at hL
  exact sub_eq_zero.mp (norm_eq_zero.mp hL.symm)

theorem rebuild_bound (f : X → D → E)
    (hf : ∀ x : X, ‖x‖ ≤ 1 → ∀ y : D, ‖y‖ ≤ 1 → ‖f x y‖ ≤ C) :
    ‖p.rebuild f‖ ≤ (∑ i, ∑ j, ‖p.entry (E := E) i j‖) * C := by
  rw [rebuild,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (p.entry i j).le_opNorm_of_le (hf _ (p.table.small i) _ (p.column.small j))

end Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
