module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Off
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Wall
import Mathlib.Tactic.Linarith

/-! The exterior bound for every polynomial follows from the motion of
off-plane tables. Passing to subsequences turns frequent samples into
an eventual estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed (Observable prediction)
open Stress.Multiple.Expansion.Window (Table)
open Equator.Rigid (Measured axialUnit axialUnit_limit Growth)
open Equator.Law (dimension)
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {R : Spacing} {L M ρ : ℝ}

/-- Every off-plane exterior table moves around every wall input on
every sequence of lattices approaching the given magnetic law. -/
def Travels (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (L M ρ : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q) →
    ∀ (X : ∀ i, Wall.Test (r i)) (P : ℝ), 0 ≤ P →
      (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ P) →
      ∀ {ι : Type} [Fintype ι] (A : Table ι), A.compact →
        (∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → ρ*R.val < radius x ∧ x 0 ≠ 0) →
        Moves ν S (axialUnit hν) (sampleMesh R ∘ r) r (fun i => (X i).val) A
          (dimension p Q) R.val ρ L M

private theorem eventually_of_frequently {P : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ᶠ i in atTop, P (φ i)) : ∀ᶠ i in atTop, P i := by
  by_contra hn
  obtain ⟨φ,hφ,hn'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  exact (h φ hφ).exists.elim fun i hi => hn' i hi

theorem beyond (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ρ : ℝ in atTop, ∀ {p : RealTest} {Q : FieldLaw 2} {R : Spacing},
      p ≠ 0 → Measured ν S p → Q ∈ clusterLaws ν S p →
      Travels hν S p Q R L M ρ → Signal.Beyond hν S p Q R ρ C := by
  obtain ⟨C,hC,hlim⟩ := limit_moves (z := axialUnit hν) hν hS hL hM
  refine ⟨C,hC.le,?_⟩
  filter_upwards [hlim,eventually_gt_atTop (16:ℝ)] with ρ hh hρ
  intro p Q R hp hw hQ hT r hr hl X P hP hx
  have ha : Vanishing (sampleMesh R ∘ r) := (vanishing R).comp hr
  have hrad := (radius_limit R).comp hr
  suffices haway : Off.Away hν S (sampleMesh R ∘ r) (fun i => (X i).val) Q (ρ*R.val) (C*P) from
    fun {_} _ A hA hout ε hε => Off.full hν hS hp hw ha hl hr hrad
      (mul_lt_mul_of_pos_right hρ R.property) X hP hx (mul_nonneg hC.le hP) haway A hA hout ε hε
  intro ι _ A hA hout ε hε
  refine eventually_of_frequently fun φ hφ => ?_
  have hφ' := hφ.tendsto_atTop
  have hr' := hr.comp hφ'
  have hl' := hl.comp hφ'
  have hx' := hφ'.eventually hx
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hlim' := axialUnit_limit hν hS hp ((vanishing R).comp hr') hl' (hg.unit hν hS hp hQ)
  have hs := (Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ).normalized
  exact hh hlim' hs R.property hr' ((radius_limit R).comp hr') hP hx' hA hout
    (hT (r ∘ φ) hr' hl' (fun i => X (φ i)) P hP hx' A hA hout) ε hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
