module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Square
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice

/-! Probe the marker and the magnetic reference against the same
bounded continuous readout of the sampled field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open Letter
open scoped Topology BoundedContinuousFunction
local notation "Ω" => SpinConfiguration 2

def Paired (ν : State) (S : LatticeFamily) (l : Filter ℕ) (D : ℕ → ℕ) (μ : FieldLaw 2)
    (F : ℕ → Ω → ℝ) (X : Row) : Prop :=
  ∀ G : Field 2 →ᵇ ℝ,
    Tendsto (fun k => ∫ σ, F k σ * G (sample ν S (D k) σ) ∂ν.toMeasure)
      l (𝓝 (∫ ω, X.apply ω * G ω ∂μ.toMeasure))

variable {l : Filter ℕ} {D : ℕ → ℕ} {μ : FieldLaw 2} {ν : State} {S : LatticeFamily}
    {F : ℕ → Ω → ℝ} {X : Row} {ψ : RealTest}

theorem continuous_sample (ν : State) (hS : IsRawField S) (d : ℕ) :
    Continuous (sample ν S d) :=
  (continuous_const_smul _).comp (IsLatticeField.continuous hS (Bump.mesh d))

theorem sampled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (G : Field 2 →ᵇ ℝ) :
    Tendsto (fun k => ∫ σ, G (sample ν S (D k) σ) ∂ν.toMeasure) l
      (𝓝 (∫ ω, G ω ∂μ.toMeasure)) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl G).congr fun k => ?_
  exact (Restart.sample_integral hν hS _ G.continuous.measurable).symm

theorem marker (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (h : Restart.Approx ν S l D F X.apply) : Paired ν S l D μ F X := by
  intro G
  obtain ⟨M,hM⟩ := h.bounded
  let Y : Field 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    X.apply X.continuous_apply M (fun _ => (Real.norm_eq_abs _).trans_le (hM _))
  have hy := sampled hν hS hl (Y*G)
  have hg := sampled hν hS hl (G*G)
  change Tendsto (fun k => ∫ σ, G (sample ν S (D k) σ) * G (sample ν S (D k) σ) ∂ν.toMeasure) l
    (𝓝 (∫ ω, G ω * G ω ∂μ.toMeasure)) at hg
  simp only [← sq] at hg
  let E (k : ℕ) (σ : Ω) := F k σ - X.apply (sample ν S (D k) σ)
  have hi (k : ℕ) := G.continuous.comp (continuous_sample ν hS (D k))
  have he : Tendsto (fun k => ∫ σ, E k σ * G (sample ν S (D k) σ) ∂ν.toMeasure)
      l (𝓝 0) := by
    have hu := h.error.sqrt.mul hg.sqrt
    rw [Real.sqrt_zero,zero_mul] at hu
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hu)
    rw [Real.norm_eq_abs]
    exact OrderedPhase.Wick.abs_integral_mul_le_sqrt (h.integrable_error k)
      (((hi k).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have ht := he.add hy
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  have h₁ := (((h.source k).sub (h.realized k)).mul (hi k)).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h₂ := ((h.realized k).mul (hi k)).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  erw [← integral_add h₁ h₂]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (F k σ - X.apply (sample ν S (D k) σ)) * G (sample ν S (D k) σ) +
    X.apply (sample ν S (D k) σ) * G (sample ν S (D k) σ) = _
  rw [sub_mul,sub_add_cancel]

def reference (ν : State) (ψ : RealTest) (d : ℕ) :=
  Match.magnetic (box d) (Stair.window ν d ψ) 0

theorem reference_sample (ν : State) (hS : IsRawField S) (hψ : Stair.Interior ψ)
    (d : ℕ) (σ : Ω) : reference ν ψ d σ = (magnetic ψ).apply (sample ν S d σ) := by
  have he := Stair.field_raw ν hS hψ d 0 0 σ
  have hz : shift (Stress.Fixed.Construction.Mesh.Root.Block.center 0 d 0) σ = σ := by
    funext x
    simp [shift,Stress.Fixed.Construction.Mesh.Root.Block.center]
  rw [Stair.field,hz,Pack.origin] at he
  exact he

theorem reference_paired (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) μ)
    (hψ : Stair.Interior ψ) :
    Paired ν S l D μ (fun k => reference ν ψ (D k)) (magnetic ψ) := by
  intro G
  simp_rw [reference_sample ν hS hψ]
  refine (linear hl (componentTest 0 ψ) G).congr fun k => ?_
  exact (Restart.sample_integral hν hS _
    ((magnetic ψ).continuous_apply.mul G.continuous).measurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
