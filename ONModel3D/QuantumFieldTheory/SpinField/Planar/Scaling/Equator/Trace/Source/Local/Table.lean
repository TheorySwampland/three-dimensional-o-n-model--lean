module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Away
import Mathlib.Tactic.FinCases
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Flow

/-! Exact reduction of the two signed circulation tables. For the
reference pair fix the first position so the second position can be
cut off without changing any spin correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory
open Selection.Observation.Estimate
open Selection.Observation.Estimate renaming weight → testWeight
open Difference (spike)

variable {B : Finset Site}

def pinned (W : Fin 2 → Site → ℝ) (g : (Fin 2 → Site) → ℝ) (z : Site) :=
  mask (mask W 0 (spike z)) 1 (fun y => g ![z, y])

theorem smear_pinned (W : Fin 2 → Site → ℝ) (g F : (Fin 2 → Site) → ℝ) :
    smear B W (fun x => g x * F x) =
      ∑ z ∈ B, smear B (pinned W g z) F := by
  rw [smear]
  simp only [pinned, smear, mass_mask]
  rw [Finset.sum_comm (s := B)]
  refine Finset.sum_congr rfl fun y _ => ?_
  let x := tupleEmbedding 2 B y
  have hy : tupleEmbedding 2 B y 0 ∈ B := (y 0).property
  have he : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
  simp [spike, hy, mul_assoc, show
    ![tupleEmbedding 2 B y 0, tupleEmbedding 2 B y 1] = tupleEmbedding 2 B y from he]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {C : ℝ} {U : Discrete.Raw}

theorem table (hν : IsFreeBoundaryState betaChi ν) (hU : Stress.Fixed.Construction.Mesh.Local ν U r C)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (hs : Supported B (samples ν a f))
    (H : ℕ) (k : Fin n) (i j : Fin 3) (y : Site) :
    ∑' x, testWeight ν a f x *
        (Ward.potential a H (x k) i j y * Ward.circulation ν U l x i j y) =
      curl B (mask (samples ν a f) k (fun z => Ward.potential a H z i j y)) l ν U i j y :=
  (weighted ν a f hs k (fun z => Ward.potential a H z i j y)
    (fun x => Ward.circulation ν U l x i j y)).trans (smear_circulation B _ l hν hU i j y)

theorem paired_table (hν : IsFreeBoundaryState betaChi ν)
    (hU : Stress.Fixed.Construction.Mesh.Local ν U r C)
    (l : Fin 2 → Fin 2) (f : Fin 2 → RealTest) (hs : Supported B (samples ν a f))
    (m : ℕ) (H : (Fin 2 → Site) → ℕ) (k : Fin 2) (i j : Fin 3) (y : Site) :
    ∑' x, testWeight ν a f x * Contact.retained m x *
        (Ward.potential a (H x) (x k) i j y * Ward.circulation ν U l x i j y) =
      ∑ z ∈ B, curl B (pinned (samples ν a f)
        (fun x => Contact.retained m x * Ward.potential a (H x) (x k) i j y) z) l ν U i j y := by
  let g (x : Fin 2 → Site) := Contact.retained m x * Ward.potential a (H x) (x k) i j y
  let F (x : Fin 2 → Site) := Ward.circulation ν U l x i j y
  refine Eq.trans ?_ ((hs.full (fun x => g x * F x)).trans ((smear_pinned _ g F).trans ?_))
  · exact tsum_congr fun x => by
      change testWeight ν a f x * _ * _ = testWeight ν a f x * (_ * _)
      simp only [g, F, mul_assoc]
  · exact Finset.sum_congr rfl fun z _ => smear_circulation B _ l hν hU i j y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
