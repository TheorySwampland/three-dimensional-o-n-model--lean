module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Model
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite rank for a point-source level

Every finite independent list has a nonsingular mirror matrix.
The same annular estimate bounds the length of all such lists.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Layer

open Grading
open Construction.Visible

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℝ E}
    {H : ℝ → Form E} {C : ℝ} {k : ℕ}

open Module

variable (P : Model ν n L p H)

include P in
theorem Model.count (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hC : 0 < C) (he : Wall.ContinuousEstimate C)
    (hn : Tendsto n atTop atTop) (hh : Positive (H 1))
    (hk : (k : Cardinal) ≤ Module.rank ℝ L) :
    (k : ℝ) ≤ Real.exp 1 * (C * (256 : ℝ) ^ p) ^ 2 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hk
  let M := Matrix.of fun i j => H 1 (f i) (f j)
  have hM : M.det ≠ 0 := by
    let _ : InnerProductSpace.Core ℝ E := hh.core
    let _ : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
    let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore hh.core.toCore
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
      (hf.map' L.subtype L.ker_subtype)
  have hu : (0 : ℝ) < 1/2 := by norm_num
  refine Layer.count (P := M) (q := fun _ => p) hν ht hC he hn (PointSource.image_ne hu)
    (twice_limit hn hu) (U := P.left ∘ f) (V := P.right ∘ f)
    (fun _ => P.inner _) (fun _ => P.outer _) (fun i j => ?_) hM
  simpa only [show 2 * (1/2 : ℝ) = 1 by norm_num] using! P.pair _ hu (f i) (f j)

include P in
theorem Model.finite (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hh : Positive (H 1)) :
    FiniteDimensional ℝ L := by
  obtain ⟨C, hC, he⟩ := Wall.continuousEstimate ht
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp 1 * (C * (256 : ℝ) ^ p) ^ 2)
  have h : Module.rank ℝ L < k :=
    lt_of_not_ge fun hle => hk.not_ge (P.count hν ht (zero_lt_one.trans_le hC) he hn hh hle)
  exact Module.rank_lt_aleph0_iff.mp (h.trans Cardinal.natCast_lt_aleph0)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
