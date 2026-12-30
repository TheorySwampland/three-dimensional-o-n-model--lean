module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Preparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Select the exterior templates after the ratio, and allow any sufficiently large constant in the endpoint weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical NonGaussian MeasureTheory Filter
open Eliminate (low Label realize)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside diagram diagram_bound remove_annular)
open Mobius.Table.Annular (kit)
open Diagram (Graph)
open ContinuousLinearMap (adjoint)

variable {Q : FieldLaw 2} {Δ a b A B : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ 44)] {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {c : κ → Label a b →₀ ℝ}

/-- A pair of templates ready for the response at the chosen ratio. -/
structure Ready (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (c : κ → Label a b →₀ ℝ) (d : κ → Outside →₀ ℝ) (A B : ℝ) : Prop where
  inner : Preparation s e c
  outer : Exterior s e d B
  protect : 4096 ≤ A
  ratio : A^2 < B
  gram : ‖(adjoint (realize e d Q Δ)).comp (realize e c Q Δ) - 1‖ ≤ 1/4

namespace Preparation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- The quantifier order leaves room for the lattice inequalities before
the ratio is fixed and for the arm estimates before the cost is fixed. -/
theorem ready (h : Preparation s e c) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hA : 4096 ≤ A) :
    ∀ᶠ B : ℕ in atTop, ∃ d : κ → Outside →₀ ℝ, Ready s e c d A B ∧
      ∀ᶠ C : ℝ in atTop, 0 < C ∧ Diagram.Weight.Bound C (fun ω : Graph A B =>
        diagram (normalizedKernel Q) Δ (kit e c d) B ω.2.val) := by
  obtain ⟨M,hM,hc⟩ := remove_annular e hν hS hp hw hQ s.system h.radius h.project h.near
  filter_upwards [hc,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (A^2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with B hB hr hB₁
  obtain ⟨d,hd⟩ := s.exterior e hν hS hp hQ hB₁
  obtain ⟨hg,hk⟩ := hB d hd.near
  obtain ⟨C₀,hC₀,hb⟩ := diagram_bound (k := kit e c d) hν hS hp hw hQ s.system hM hA
    hr (fun hx hm => hk hx hm)
  refine ⟨d,⟨h,hd,hA,hr,hg⟩,?_⟩
  filter_upwards [eventually_ge_atTop C₀] with C hC
  refine ⟨hC₀.trans_le hC,fun ω => (hb ω.1 ω.2.val ω.2.property).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀.le hC _) (by positivity)

end Preparation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
