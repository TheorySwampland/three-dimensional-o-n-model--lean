module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Bounds

/-! Use the fixed two-color grid as the Gaussian annular report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Critical NonGaussian MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Height.Distance
open scoped InnerProductSpace

def size (M : ℝ) (k : ℕ) : ℕ :=
  Fintype.card (↥(labels M k) × Fin 2)

def index (M : ℝ) (k : ℕ) : Fin (size M k) ≃ ↥(labels M k) × Fin 2 :=
  (Fintype.equivFin (↥(labels M k) × Fin 2)).symm

def design (W : Grid.Window) {M : ℝ} (hM : 1 ≤ M) {k : ℕ} (hk : 4 ≤ (k:ℝ)) :
    Design (size M k) where
  W := W
  k := k
  hk := hk
  M := M
  hM := hM
  z i := (index M k i).1.val
  center i := mem_labels.mp (index M k i).1.property
  color i := (index M k i).2

private theorem kept_signal {M : ℝ} (hM : 1 ≤ M) {k s : ℕ}
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hs : 4*(k:ℝ) ≤ (s:ℝ)/M)
    (W : Grid.Window) (ν : Grid.Law) (x : Profile) (i : Fin (size M k))
    (σ : SpinConfiguration 2) :
    Block.kept (net hk D hs) W ν (2*256*s) phase false (label M k)
        Finset.univ x (index M k i) σ =
      Gap.Report.signal 256 s ((design W hM hk).coeff ν s
        (fun j => x (index M k j).1.val)) σ i := by
  have hs' : 4 ≤ (s:ℝ)/M := by linarith only [hk,hs]
  rw [Block.kept,ite_eq_left (Finset.mem_univ _)]
  change W.channel ν (2*256*s) k ((s:ℝ)/M) 1 (x (index M k i).1.val)
    ((net hk D hs).point phase (false,(index M k i).1.val)) none (index M k i).2 σ = _
  rw [point_phase]
  exact (design W hM hk).signal ν hs' (fun j => x (index M k j).1.val) i σ

theorem supported {M : ℝ} (hM : 1 ≤ M) {k s : ℕ} (hk : 4 ≤ (k:ℝ)) (D : ℝ)
    (hs : 4*(k:ℝ) ≤ (s:ℝ)/M) (W : Grid.Window) (ν : Grid.Law) (x : Profile)
    (i : ↥(labels M k) × Fin 2) :
    DependsOn (Block.kept (net hk D hs) W ν (2*256*s) phase false (label M k) Finset.univ x i)
      (annulus 256 s : Set Site) := by
  obtain ⟨j,rfl⟩ := (index M k).surjective i
  intro σ τ h
  rw [kept_signal hM hk D hs W ν x j σ,kept_signal hM hk D hs W ν x j τ]
  unfold Gap.Report.signal
  exact Finset.sum_congr rfl fun z hz => by rw [h z (Gap.Report.window_annulus 256 s hz)]

theorem table {M : ℝ} (hM : 1 ≤ M) {k s : ℕ} (hk : 4 ≤ (k:ℝ)) (D : ℝ)
    (hs : 4*(k:ℝ) ≤ (s:ℝ)/M) (W : Grid.Window) (ν : Grid.Law) (θ : Height.Table) :
    let S := Block.kept (net hk D hs) W ν (2*256*s) phase false (label M k) Finset.univ
    ∃ u : Fin (size M k) → ℝ, (∀ i, u i ∈ Set.Icc 1 2) ∧
      ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 s)),
        IsAnnulusLaw 256 s π ∧
          matchingError 256 s π Noise.gaussian ((design W hM hk).coeff ν s u) ≤
            Height.Endpoint.tv (XY.freeLaw betaChi (annulus 256 s)) (S (Height.level k D (0,θ)))
              (shell s) (shell (256*s))/2 := by
  let x := Height.level k D (0,θ)
  let u := fun i : Fin (size M k) => x (index M k i).1.val
  refine ⟨u,fun i => Height.level_mem k D (0,θ) (index M k i).1.val,?_⟩
  exact Noise.matching_le s (index M k)
    (Block.kept (net hk D hs) W ν (2*256*s) phase false (label M k) Finset.univ x)
    ((design W hM hk).coeff ν s u) (kept_signal hM hk D hs W ν x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
