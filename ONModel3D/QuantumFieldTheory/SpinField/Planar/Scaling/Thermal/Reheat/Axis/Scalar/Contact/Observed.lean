module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Shell

/-! Only the conditional second moment of the microscopic stress
is measured. The Gibbs map makes its readout local to the shell
and leaves each of the two point correlations unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress (position)
open Stress.Fixed.Gap.Visitor (unitShell)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

structure ScalarTest (T : Finset Site) (W : Ω → ℝ) : Prop where
  continuous : Continuous W
  invariant : ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) σ, W (rotateConfig U σ) = W σ
  support : DependsOn W (T : Set Site)

def Observed (b : ℕ → Length.Band) (a z : ℕ → Spacing) (F : Entries) (r : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ unitShell, ∀ i j,
    ∃ᶠ n in atTop,
      let T := patch (a n) s u
      ∃ W : Ω → ℝ, ScalarTest T W ∧
        (∫ σ, (project (b n) T W σ)^2 ∂(XY.freeState (b n)).toMeasure) ≤ C^2 ∧
        |blowUp (pairTensor F r) 0 s i j u - weight (b n) (a n) (z n) W r| ≤ δ ∧
        |blowUp (pairTensor F 1) 0 s i j u - weight (b n) (a n) (z n) W 1| ≤ δ

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {F : Entries} {r : ℝ}

theorem Observed.local (h : Observed b a z F r) (ha : Vanishing a) (hr : 0 < r) :
    Local b a z F r := by
  intro δ hδ
  obtain ⟨C,hC,ht⟩ := h δ hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,shell_patch hr ha] with s hs hp u hu i j
  refine ((hs u hu i j).and_eventually (hp u hu)).mono ?_
  rintro n ⟨⟨W,hW,hW₂,h₁,h₂⟩,hsu,hdis,h₀,hx,hy⟩
  let T := patch (a n) s u
  have hd := project_depends (b n) T hW.continuous hW.support
  refine ⟨project (b n) T W,⟨project_continuous _ _ hW.continuous,
    project_invariant _ _ hW.continuous hW.invariant,hd.mono (Finset.coe_subset.mpr hsu),
    hd.mono ?_,hW₂⟩,?_,?_⟩
  · exact fun _ hx' => Finset.disjoint_left.mp hdis hx'
  · rw [weight,project_pair _ _ hW.continuous h₀ hx]
    exact h₁
  · rw [weight,project_pair _ _ hW.continuous h₀ hy]
    exact h₂

theorem Observed.same (h : Observed b a z F r) (hS : IsRawField S)
    (hw : Realization S b a z P) (hr : 0 < r) : sameGerm P F r 0 0 :=
  (h.local hw.fine hr).same hS hw hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
