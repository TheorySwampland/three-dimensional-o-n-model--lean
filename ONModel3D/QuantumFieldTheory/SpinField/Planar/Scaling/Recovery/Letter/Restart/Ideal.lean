module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Table

/-! At a fixed restart step the ideal update has a deterministic limit
on the terminal magnetic field. Both tagged sensors read the same
field, including every auxiliary window in the normalization. -/

@[expose] public section
noncomputable section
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

variable {I J : Type} [Fintype I] [Fintype J]
    (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t Δ : ℝ)

def vector (X : Fin 2 → Sphere.Row) (ω : Field 2)
    (d : Normalize.Slot (Option I × Fin 2) J) :=
  ∑ i ∈ box m, Stair.coefficient m (Tag.menu ψ f) g d i *
    (z * ((X (Stair.color J Prod.snd d)).translate Δ (embed i)).apply ω)

def gap (X Y : Fin 2 → Sphere.Row) (ω : Field 2) :=
  let T := Normalize.table J t (Tag.channel e R freq)
  Draw.variation (T (vector ψ f g m z Δ X ω)) (T (vector ψ f g m z Δ Y ω))

omit [Fintype I] [Fintype J] in
theorem coordinate (hS : IsRawField S)
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (d : Normalize.Slot (Option I × Fin 2) J) :
    Approx ν S l D (fun k σ => Noise.vector ψ f g m z (P k) 0 σ d)
      (fun ω => vector ψ f g m z Δ X ω d) := by
  let j := Stair.color J (Prod.snd : Option I × Fin 2 → Fin 2) d
  have ha (i : Site) := translated hS (hP j) (fun k => (hp k).vector.continuous j) Δ i
  have hz (n : ℕ) : center 0 n 0 = 0 := by simp only [center,smul_zero,zero_add]
  simp only [Noise.vector,Noise.average,coarse,blend,place,hz,vector]
  exact Approx.sum (box m) fun i _ =>
    ((ha i).mul z).mul (Stair.coefficient m (Tag.menu ψ f) g d i)

theorem limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (hQ : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j))
    (hq : ∀ k, Tag.Aligned (D k) (Q k).read)
    {C : ℝ} (hR : Draw.Stable R C) (ht : 0 < t) (ht' : t ≤ 1) :
    Tendsto (fun k => ∫ σ, (Noise.idealGap ψ f R e freq g m z t (P k) (Q k) 0 σ)^2
      ∂ν.toMeasure) l (𝓝 (∫ ω, (gap ψ f R e freq g m z t Δ X Y ω)^2 ∂μ.toMeasure)) := by
  have hT := Normalize.stable J (Tag.channel_stable e freq hR) ht ht'
  have hx := coordinate ψ f g m z Δ hS hP hp
  have hy := coordinate ψ f g m z Δ hS hQ hq
  exact (Approx.variation (Approx.mass hT hx) (Approx.mass hT hy)).square hν hS hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal
end
