module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Visit

/-! For an arbitrary bounded row of interior magnetic windows,
the error measured in a translated cell has precisely its
origin distribution under the translation-invariant spin law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory StatisticalMechanics Critical NonGaussian Scaling Layer.Match Filter
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {X : Sphere.Row}
    {l : Filter ℕ} {L : ℕ → ℕ} {F : ℕ → Ω → ℝ}

theorem shift_component (i : Site) (j : Fin 2) (f : RealTest) :
    componentTest (N := 2) j ((SchwartzMap.compSubConstCLM ℝ (embed i)) f) =
      Bump.translate i (componentTest j f) := by
  apply SchwartzMap.ext
  intro x
  rfl

theorem sample_shift (ν : ProbabilityMeasure Ω) (hS : IsRawField S)
    (h : X.localCell) (n : ℕ) (i : Site) (σ : Ω) :
    (X.shifted i).apply (Sphere.sample ν S n σ) =
      X.apply (Sphere.sample ν S n (shift (center 0 n i) σ)) := by
  refine congrArg X.rule (funext fun k => ?_)
  change Sphere.sample ν S n σ
    (componentTest (N := 2) (X.color k) ((SchwartzMap.compSubConstCLM ℝ (embed i)) (X.test k))) = _
  rw [shift_component]
  have he := Stair.field_raw ν hS (f := X.test k) (h.2 k) n 0 (X.color k) (shift (center 0 n i) σ)
  rw [Pack.origin] at he
  refine (Stair.field_raw ν hS (f := X.test k) (h.2 k) n i (X.color k) σ).symm.trans
    (Eq.trans ?_ he)
  have hz (τ : Ω) : shift (center 0 n 0) τ = τ := by
    funext x
    simp only [shift,center,smul_zero,zero_add]
  rw [Stair.field,Stair.field,hz]

theorem visit_of_origin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : X.localCell) (hb : X.bounded) (hf : ∀ k, Measurable (F k))
    (ho : Tendsto (fun k => ∫ σ, (F k σ - X.apply (Sphere.sample ν S (L k) σ))^2
      ∂ν.toMeasure) l (𝓝 0)) : Sphere.Visit ν S l L F X := by
  refine ⟨h,hb,fun i => ho.congr fun k => ?_⟩
  have hs : Measurable (Sphere.sample ν S (L k)) :=
    (continuous_const_smul _).measurable.comp (hS _).1
  have hm : Measurable fun σ => (F k σ - X.apply (Sphere.sample ν S (L k) σ))^2 :=
    ((hf k).sub (X.continuous_apply.measurable.comp hs)).pow_const _
  simp_rw [sample_shift ν hS h]
  exact (Stiffness.Stem.integral_shift (Threshold.state_of_free hν).stationary _ hm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
