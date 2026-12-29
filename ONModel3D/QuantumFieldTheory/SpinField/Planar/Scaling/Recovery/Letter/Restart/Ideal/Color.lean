module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Ideal.Mean

/-! A spin coordinate exchange before taking the terminal field
limit identifies the second moments of equally weighted differences.
The two limiting rows need no chosen transformation law. -/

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

variable (Δ : ℝ) (V : Finset Site) (a : Site → ℝ)

def lattice {L : ℕ} (P Q : Sensor (A × Tag.Bits) 0 L) (j : Fin 2) (σ : Ω) : ℝ :=
  ∑ i ∈ V, a i * (Tag.average P j (shift (center 0 L i) σ) -
    Tag.average Q j (shift (center 0 L i) σ))

def difference (X Y : Fin 2 → Sphere.Row) (j : Fin 2) (ω : Field 2) : ℝ :=
  ∑ i ∈ V, a i * (((X j).translate Δ (embed i)).apply ω -
    ((Y j).translate Δ (embed i)).apply ω)

theorem weighted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (hQ : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j))
    (hq : ∀ k, Tag.Aligned (D k) (Q k).read)
    (j : Fin 2) :
    Tendsto (fun k => ∫ σ, (lattice V a (P k) (Q k) j σ)^2 ∂ν.toMeasure) l
      (𝓝 (∫ ω, (difference Δ V a X Y j ω)^2 ∂μ.toMeasure)) := by
  have hx (i : Site) := translated hS (hP j) (fun k => (hp k).vector.continuous j) Δ i
  have hy (i : Site) := translated hS (hQ j) (fun k => (hq k).vector.continuous j) Δ i
  exact (Approx.sum V (fun i _ => ((hx i).sub (hy i)).mul (a i))).square hν hS hl

theorem exchange_cost (hν : IsFreeBoundaryState betaChi ν) {L : ℕ}
    {P Q : Sensor (A × Tag.Bits) 0 L} (hp : Tag.Aligned L P.read)
    (hq : Tag.Aligned L Q.read) (j b : Fin 2) :
    (∫ σ, (lattice V a P Q j σ)^2 ∂ν.toMeasure) =
      ∫ σ, (lattice V a P Q b σ)^2 ∂ν.toMeasure := by
  have hc : Continuous fun σ => (lattice V a P Q j σ)^2 :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (((hp.vector.continuous j).comp (continuous_shift _)).sub
        ((hq.vector.continuous j).comp (continuous_shift _)))).pow 2
  have he (σ : Ω) : lattice V a P Q j (rotate (exchange j b) σ) =
      lattice V a P Q b σ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change a i * (Tag.average P j (PhaseDiagram.rotateConfig (exchange j b) (shift (center 0 L i) σ)) -
      Tag.average Q j (PhaseDiagram.rotateConfig (exchange j b) (shift (center 0 L i) σ))) = _
    rw [hp.vector.swap,hq.vector.swap]
  simpa only [he] using ((Threshold.reflected hν).2.1.integral_rotate (exchange j b) hc).symm

theorem color [l.NeBot] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (hQ : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j))
    (hq : ∀ k, Tag.Aligned (D k) (Q k).read)
    (j b : Fin 2) :
    (∫ ω, (difference Δ V a X Y j ω)^2 ∂μ.toMeasure) =
      ∫ ω, (difference Δ V a X Y b ω)^2 ∂μ.toMeasure := by
  have hj := weighted Δ V a hν hS hl hP hp hQ hq j
  have hb := weighted Δ V a hν hS hl hP hp hQ hq b
  exact tendsto_nhds_unique (hj.congr fun k => exchange_cost V a hν (hp k) (hq k) j b) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal
end
