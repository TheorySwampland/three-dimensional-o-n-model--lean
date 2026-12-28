module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Root

/-! # The real Gaussian network on all admissible coarse meshes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology

variable {ν : Grid.Law} {α a D q d : ℝ} {k : ℕ}

/-- All powers and constants can be chosen before choosing the depth
and aperture. The width threshold may depend on those choices. -/
theorem gaussian (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hplane : Planes ν α)
    (hsec : SectorBound ν (Grid.Window.standard k hk) k d a D q) :
    ∃ γ c H p : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧ 0 < H ∧ 0 ≤ p ∧
      ∀ A κ : ℝ, 0 < A → Parameters α κ → κ * A * 3 < 1 →
        VaryRoot ν (Grid.gaussian ν k hk d) α κ A 2040 γ c H p := by
  obtain ⟨γ,c,hγ,hγ',hc',hb⟩ := varying_root hν ht
  let W := Grid.Window.standard k hk
  have ha' := half_pos (half_pos ha)
  have hχ := jointCoefficient_pos W k (by positivity : 0 ≤ 2 * D)
  have hp : 0 ≤ comparisonPower (q+37) :=
    (by norm_num : (0:ℝ) ≤ 27).trans (le_max_left _ _)
  refine ⟨γ,_,_,_,hγ,hγ',Heat.rate_pos (γ := γ) hc' ha',
    Nets.price_pos hk W (jointCoefficient k W (2*D)),hp,?_⟩
  intro A κ hA hκ hsize
  exact hb hκ hk d hA le_rfl ha' hχ.le
    (estimates W (Grid.Window.standard_even k hk) hν hκ hk hA hsize ha hD hq hc hplane hsec)

theorem varying_gaussian (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hplane : Planes ν α)
    (hsec : SectorBound ν (Grid.Window.standard k hk) k d a D q) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ A κ : ℝ, 1 < A → 1 < A * γ →
      Parameters α κ → κ * A * 3 < 1 → ∃ c H p : ℝ, 0 < c ∧ 0 < H ∧ 0 ≤ p ∧
        VaryRoot ν (Grid.gaussian ν k hk d) α κ A 2040 γ c H p := by
  obtain ⟨γ,c,H,p,hγ,hγ',hc',hH,hp,h⟩ := gaussian hν ht hk ha hD hq hc hplane hsec
  exact ⟨γ,hγ,hγ',fun A κ hA _ hκ hsize =>
    ⟨c,H,p,hc',hH,hp,h A κ (zero_lt_one.trans hA) hκ hsize⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
