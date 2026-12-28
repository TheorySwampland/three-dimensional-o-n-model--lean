module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Mesh

/-! The Ward detector on the reciprocal-integer lattice. The original
reference stencil is tested at its measured external scale. The convergence
argument on this pair of probes only uses separated lattice words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {L : ℕ → Test → ℝ} {c : Part → ℕ → ℝ}

/-- Spacing exactly 1/n for n positive, with spacing one at zero. -/
def mesh (n : ℕ) : Spacing := integerMesh (n - 1)

theorem mesh_vanishing : Vanishing mesh :=
  (show Tendsto (fun k => (integerMesh k).val) atTop (𝓝 0) from integerMesh_vanishing).comp
    (tendsto_sub_atTop_nat 1)

theorem mesh_val {n : ℕ} (hn : 0 < n) : (mesh n).val = (n : ℝ)⁻¹ := by
  simp only [mesh, integerMesh, inverseWidth, Nat.succPNat_coe, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hn]

theorem resolution_mesh {n : ℕ} (hn : 0 < n) : resolution (mesh n) = n := by
  rw [resolution, mesh_val hn, inv_inv, round_natCast, Int.toNat_natCast]

/-- Both cubic types use their original fixed observables. -/
def reference (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (n : ℕ) (u : Test) (p : Part) : ℝ :=
  smeared ν S Δ B z D (mesh n) n (fun _ => .reference) u.magnetic (u.window p)

/-- Only compact, divergence-free velocities, rigid on the two magnetic windows,
are required from the microscopic Ward calculation. -/
def TrueWard (μ : FieldLaw 2) (Δ : ℝ) (L : ℕ → Test → ℝ) : Prop :=
  ∀ u, Tendsto (fun n => L n u) atTop (𝓝 (wardResponse μ Δ (velocity u.stream) u.magnetic))

/-- The error when the projected response at scale n is replaced by the
two reference stencils with their leading coefficients. -/
def Replaced (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (c : Part → ℕ → ℝ) (L : ℕ → Test → ℝ) : Prop :=
  ∀ u, Tendsto (fun n => L n u - combine (reference ν S Δ B z D)
    (fun p r => c p r * D.factor p r) n u) atTop (𝓝 0)

theorem tendsto_reference (hS : IsRawField S) (ht : IsConformalStressTensor μ K Δ B G T)
    (hsep : Separated ν Δ B z D (correlations G) mesh) (u : Test) (p : Part) :
    Tendsto (fun n => reference ν S Δ B z D n u p) atTop (𝓝 (reading T u p)) :=
  ContactGrid.tendsto_smeared_of_distinct (W := fun _ => .reference) hS mesh_vanishing hsep
    (fun _ => trivial) ht.conformal ht.insertion u.compact_magnetic (u.isWindow p)
    (u.separated p)

/-- The measured factors normalize both projected response coefficients,
with no rate assumed for the Ward identity and no a priori lower bound. -/
theorem tendsto_products (hS : IsRawField S) (ht : IsConformalStressTensor μ K Δ B G T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ)
    (hsep : Separated ν Δ B z D (correlations G) mesh)
    (hw : TrueWard μ Δ L) (hr : Replaced ν S Δ B z D c L) (p : Part) :
    Tendsto (fun n => c p n * D.factor p n) atTop (𝓝 1) := by
  refine (detects_reading ht hm hΔ).solve (b := fun p n => c p n * D.factor p n)
    (tendsto_reference hS ht hsep) (fun u => ?_) p
  rw [reading_sum ht.insertion ht.ward u]
  have h := (hw u).sub (hr u)
  rw [sub_zero] at h
  exact h.congr fun _ => sub_sub_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
