module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Translate

/-! Two simultaneous restart visits give convergence of the
square of every finite weighted sum of integer translates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory StatisticalMechanics Filter Critical NonGaussian Scaling Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Stress.Multiple.Expansion.Window (placeTest_image)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {l : Filter ℕ} {D : ℕ → ℕ}
    {F G : ℕ → Ω → ℝ} {X Y : Sphere.Row} {μ : FieldLaw 2}

theorem shift_translate (X : Sphere.Row) (Δ : ℝ) (i : Site) :
    X.shifted i = X.translate Δ (embed i) := by
  refine congrArg X.map (funext fun f => ?_)
  apply SchwartzMap.ext
  intro x
  simpa only [SchwartzMap.compSubConstCLM_apply,Sphere.unit,one_smul,sub_add_cancel,Real.one_rpow,one_mul] using
    (placeTest_image Δ Sphere.unit (embed i) f (x - embed i)).symm

theorem shifted_apply (X : Sphere.Row) (i : Site) (ω : Field 2) :
    (X.shifted i).apply ω = X.apply (ω.comp (Bump.translate i)) := by
  refine congrArg X.rule (funext fun k => ?_)
  exact congrArg ω (shift_component i (X.color k) (X.test k))

theorem shifted_continuous (ν : ProbabilityMeasure Ω) (hS : IsRawField S)
    (h : X.localCell) (n : ℕ) (i : Site) :
    Continuous fun σ => (X.shifted i).apply (Sphere.sample ν S n σ) := by
  have he (σ : Ω) : (X.shifted i).apply (Sphere.sample ν S n σ) =
      X.rule (fun j => Stair.field ν 0 n (X.test j) (X.color j) i σ) := by
    rw [shifted_apply]
    refine congrArg X.rule (funext fun j => ?_)
    exact (Stair.field_raw ν hS (f := X.test j) (h.2 j) n i (X.color j) σ).symm
  simp_rw [he]
  exact X.continuous.comp (continuous_pi fun _ => Stair.continuous_field ..)

theorem translated (hS : IsRawField S) (h : Sphere.Visit ν S l D F X)
    (hf : ∀ k, Continuous (F k)) (Δ : ℝ) (i : Site) :
    Approx ν S l D (fun k σ => F k (shift (center 0 (D k) i) σ))
      (X.translate Δ (embed i)).apply := by
  rw [← shift_translate]
  refine ⟨(X.shifted i).continuous_apply,⟨1,fun ω => ?_⟩,
    fun k => (hf k).comp (continuous_shift _),
    fun k => shifted_continuous ν hS h.localCell (D k) i,h.translated i⟩
  rw [shifted_apply]
  exact h.bounded _

theorem weighted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (h : Sphere.Visit ν S l D F X) (g : Sphere.Visit ν S l D G Y)
    (hf : ∀ k, Continuous (F k)) (hg : ∀ k, Continuous (G k))
    (Δ : ℝ) (V : Finset Site) (a b : Site → ℝ) :
    Tendsto (fun k => ∫ σ, (∑ i ∈ V, (a i * F k (shift (center 0 (D k) i) σ) +
      b i * G k (shift (center 0 (D k) i) σ)))^2 ∂ν.toMeasure) l
      (𝓝 (∫ ω, (∑ i ∈ V, (a i * (X.translate Δ (embed i)).apply ω +
        b i * (Y.translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure)) := by
  have he (i : Site) := ((translated hS h hf Δ i).mul (a i)).add
    ((translated hS g hg Δ i).mul (b i))
  exact (Approx.sum V (fun i _ => he i)).square hν hS hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
