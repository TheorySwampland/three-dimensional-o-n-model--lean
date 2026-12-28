module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plateau
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Bounds

/-! # The lattice reading from an oriented Gaussian net -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

/-- A public stationary height field independent of the Haar orientation. -/
def heights (k : ℕ) (D : ℝ) : Marks where
  Ω := Height.Label
  law := Height.law
  height := Height.level k D
  measurable := Height.measurable_level k D
  range := Height.level_mem k D

/-- The three-dimensional local stress in lattice units. The private
height scale `D` is measured in units of the net spacing. -/
def gaussian (ν : Law) (k : ℕ) (hk : 4 ≤ (k : ℝ)) (D : ℝ) : Network :=
  Net.reading (Window.standard k hk) ν (heights k D) k

variable {ν : Law} {k : ℕ} {ℓ M : ℝ}

theorem gaussian_symmetric (ν : Law) (hk : 4 ≤ (k : ℝ)) (D ℓ M : ℝ)
    (σ : SpinConfiguration 2) : (gaussian ν k hk D ℓ M σ).IsSymm :=
  tensor_symmetric _ _

theorem gaussian_traceless (ν : Law) (hk : 4 ≤ (k : ℝ)) (D ℓ M : ℝ)
    (σ : SpinConfiguration 2) : (gaussian ν k hk D ℓ M σ).trace = 0 :=
  tensor_trace _ _

theorem gaussian_cubic (ν : Law) (hk : 4 ≤ (k : ℝ)) (D ℓ M : ℝ) :
    CubicTensor (gaussian ν k hk D ℓ M) :=
  tensor_cubic _

theorem gaussian_local (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ))
    (D : ℝ) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) : Local ν (gaussian ν k hk D ℓ M)
      (Net.reach ℓ M) (Net.bound (Window.standard k hk) k * ℓ⁻¹ ^ 3 * M ^ 24) :=
  (Net.valid_plan _ _ hν hk hℓ hM).local_bound hν (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hM (by positivity) (by positivity)

/-- The local theorem on the actual rounded report schedule. -/
theorem gaussian_localBound (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k : ℝ)) (D : ℝ) {α κ A : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1) (hA : 0 ≤ A) :
    LocalBound ν (gaussian ν k hk D) (reportScale α κ) A 102
      (Net.bound (Window.standard k hk) k) 24 :=
  Net.localBound (Window.standard k hk) (heights k D) hν hk hα hκ hδ hA

theorem gaussian_contraction (ν : Law) (hk : 4 ≤ (k : ℝ)) (D ℓ M : ℝ) (c : Part) :
    (fun σ => contraction (polarization c) (gaussian ν k hk D ℓ M σ)) =
      project c (internalAverage ((Net.plan (Window.standard k hk) ν (heights k D) k ℓ M).scalars
        ν ℓ M ((k : ℝ) ^ 3) c)) :=
  tensor_contraction _ _

theorem gaussian_admissible (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ))
    (D : ℝ) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (c : Part) :
    Admissible c (fun σ => contraction (polarization c) (gaussian ν k hk D ℓ M σ)) :=
  (Net.valid_plan (Window.standard k hk) (heights k D) hν hk hℓ hM).admissible
    (Signal.rate_pos _) ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    hM (by positivity : 0 ≤ (k : ℝ) ^ 3) (by positivity) c

theorem gaussian_centered (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ))
    (D : ℝ) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (c : Part) :
    (∫ σ, contraction (polarization c) (gaussian ν k hk D ℓ M σ) ∂ν.toMeasure) = 0 :=
  (gaussian_admissible hν hk D hℓ hM c).integral_free hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
