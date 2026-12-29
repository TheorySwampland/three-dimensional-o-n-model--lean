module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
public import UniqueCFT.Entropy.Kosaki.ComplexVector
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The physical plane vector carries the real conditional reading,
viewed in the common complex plane Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable)
open Stiffness.Markov (upper reindex)
open Equator.Loop.Time.Light.Plane (Whole)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem complexVector_project)
open Recovery.Plane (face face_le)

local notation "Config" => SpinConfiguration 2

theorem turn_memLp (ν : ProbabilityMeasure Config) (h : ℕ)
    {X : Config → ℝ} (hX : IsBoundedObservable X) :
    MemLp (X ∘ reindex (turn h)) 2 ν.toMeasure := by
  obtain ⟨M,hM⟩ := hX.2
  exact MemLp.of_bound (hX.1.comp (turn_embedding h).measurable).aestronglyMeasurable M
    (.of_forall fun σ => by simpa only [Function.comp_apply,Real.norm_eq_abs] using hM (reindex (turn h) σ))

theorem turn_depends {r h : ℕ} {X : Config → ℝ}
    (hX : DependsOn X (box r : Set Site)) (hr : r ≤ h) (s : ℕ) :
    DependsOn (X ∘ reindex (turn (h+s))) (upper 0 (s : ℤ)) := by
  intro σ τ he
  refine hX fun y hy => he (turn (h+s) y) ?_
  change (s : ℤ) ≤ ((h+s : ℕ) : ℤ)-y 2
  have hy' := ((Pressure.box_mem_iff _ _).mp hy 2).2
  omega

theorem complex_toLp_ae {ν : ProbabilityMeasure Config} {F : Config → ℝ}
    (hF : MemLp F 2 ν.toMeasure) :
    ⇑(complexVector (hF.toLp F)) =ᵐ[ν.toMeasure] Complex.ofReal ∘ F :=
  (Complex.ofRealCLM.coeFn_compLp' _).trans (hF.coeFn_toLp.fun_comp Complex.ofReal)

theorem face_project_real_ae {ν : ProbabilityMeasure Config} {F : Config → ℝ}
    (hF : MemLp F 2 ν.toMeasure) :
    ⇑((lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto (complexVector (hF.toLp F))).val
      =ᵐ[ν.toMeasure] Complex.ofReal ∘ ν.toMeasure[F | face] := by
  let : Fact (face ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨face_le⟩
  change ⇑((lpMeas ℂ ℂ face 2 ν.toMeasure).starProjection (complexVector (hF.toLp F))) =ᵐ[ν.toMeasure] _
  rw [complexVector_project]
  exact (Complex.ofRealCLM.coeFn_compLp' _).trans
    ((hF.condExpL2_ae_eq_condExp (𝕜 := ℝ) face_le).fun_comp Complex.ofReal)

def V (ν : ProbabilityMeasure Config) (h : ℕ) (X : Config → ℝ) (hX : IsBoundedObservable X) :
    Whole ν :=
  (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto
    (complexVector ((turn_memLp ν h hX).toLp (X ∘ reindex (turn h))))

theorem V_ae (ν : ProbabilityMeasure Config) (h : ℕ) (X : Config → ℝ) (hX : IsBoundedObservable X) :
    ⇑(V ν h X hX).val =ᵐ[ν.toMeasure] Complex.ofReal ∘ ν.toMeasure[X ∘ reindex (turn h) | face] :=
  face_project_real_ae (turn_memLp ν h hX)

theorem V_nonneg (ν : ProbabilityMeasure Config) (h : ℕ) (X : Config → ℝ)
    (hX : IsBoundedObservable X) (hx : ∀ σ, 0 ≤ X σ) :
    ∀ᵐ σ ∂ν.toMeasure, 0 ≤ ((V ν h X hX).val σ).re ∧ ((V ν h X hX).val σ).im = 0 := by
  have hb : 0 ≤ᵐ[ν.toMeasure] ν.toMeasure[X ∘ reindex (turn h) | face] :=
    condExp_nonneg (.of_forall fun σ => hx (reindex (turn h) σ))
  filter_upwards [V_ae ν h X hX,hb] with σ hσ hσ'
  rw [hσ]
  exact ⟨hσ',rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
