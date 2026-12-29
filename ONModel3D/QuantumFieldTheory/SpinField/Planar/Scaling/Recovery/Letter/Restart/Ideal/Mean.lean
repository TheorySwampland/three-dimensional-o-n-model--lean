module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Table

/-! The squared difference of each color mean has a limit,
and its cost is charged to the variation of the two original
probability tables at the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal

open MeasureTheory StatisticalMechanics Filter Critical NonGaussian Scaling Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {l : Filter ℕ} {D : ℕ → ℕ}
    {μ : FieldLaw 2} {A : Type} [Fintype A]
    {P Q : ∀ k, Sensor (A × Tag.Bits) 0 (D k)} {X Y : Fin 2 → Sphere.Row}

theorem marker (hS : IsRawField S)
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (j : Fin 2) : Approx ν S l D (fun k => Tag.average (P k) j) (X j).apply := by
  have hz (n : ℕ) (σ : Ω) : shift (center 0 n 0) σ = σ := by
    funext x
    simp only [shift,center,smul_zero,zero_add]
  simpa only [hz,map_zero,Sphere.Row.translate_zero] using
    translated hS (hP j) (fun k => (hp k).vector.continuous j) 0 0

theorem mean (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (hQ : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j))
    (hq : ∀ k, Tag.Aligned (D k) (Q k).read)
    (j : Fin 2) :
    Tendsto (fun k => ∫ σ, (Tag.average (P k) j σ - Tag.average (Q k) j σ)^2 ∂ν.toMeasure) l
      (𝓝 (∫ ω, ((X j).apply ω - (Y j).apply ω)^2 ∂μ.toMeasure)) :=
  ((marker hS hP hp j).sub (marker hS hQ hq j)).square hν hS hl

theorem cost (ν : ProbabilityMeasure Ω) {L : ℕ} (P Q : Sensor (A × Tag.Bits) 0 L)
    (j : Fin 2) :
    (∫ σ, (Tag.average P j σ - Tag.average Q j σ)^2 ∂ν.toMeasure) ≤
      ∫ σ, (P.distance Q 0 σ)^2 ∂ν.toMeasure := by
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (Noise.integrable_square ν P Q 0) (.of_forall fun σ => ?_)
  exact sq_le_sq.mpr ((Tag.average_dist P Q j σ).trans (le_abs_self _))

theorem mean_le [l.NeBot] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (hQ : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j))
    (hq : ∀ k, Tag.Aligned (D k) (Q k).read)
    {B : ℝ} (hd : ∀ᶠ k in l, (∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure) ≤ B)
    (j : Fin 2) :
    (∫ ω, ((X j).apply ω - (Y j).apply ω)^2 ∂μ.toMeasure) ≤ B :=
  le_of_tendsto (mean hν hS hl hP hp hQ hq j)
    (hd.mono fun k hk => (cost ν (P k) (Q k) j).trans hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal
