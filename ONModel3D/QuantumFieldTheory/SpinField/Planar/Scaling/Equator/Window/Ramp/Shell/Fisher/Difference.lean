module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.ReadRisk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Risk

/-! The derivative of the white-table information charges the same
posterior prediction difference as the next magnetic observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic
open Budget.Plan.Fisher (input risk_eq_disjoint site_mem)
open NonGaussian (betaChi)

variable {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ) (Y : Panel)

theorem more_density_disjoint (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight)
    {Z : (↥Y.support × Fin 2) → Channel.Field → ℝ} (hz : ∀ j, Continuous (Z j))
    (hl : ∀ j, DependsOn (Z j) (U : Set Site)) (u v : (↥Y.support × Fin 2) → ℝ) (t : ℝ)
    (ht : curve Z u v t = input X Y) (i : ↥Y.support × Fin 2) :
    let F := fun J p => ∫ σ, Z i σ ∂(state ν X U J (D ∪ Y.read.toRight) A p).toMeasure
    (∫ p, more ν X U J P D A Z u v p t i ∂Magnetic.law ν X A) =
      ∫ p, (F (J ∪ P) p - F J p)^2 ∂Magnetic.law ν X A := by
  intro F
  have hv := union_subset hj hp
  have hd' (j) (hh : j ∈ D ∪ Y.read.toRight) : j.1 ∈ U :=
    (mem_union.mp hh).elim (hd j) fun h => hy (site_mem h)
  have hg := (more_integral X hν hj hp hd ha hz hl u v t i).2
  rw [ht,risk_eq_disjoint X Y hν hj hd ha hy he (hz i) (hl i),
    risk_eq_disjoint X Y hν hv hd ha hy he (hz i) (hl i)] at hg
  exact hg.trans (error_drop X hν subset_union_left hv hd' ha (hz i) (hl i))

theorem more_density (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : ∀ j ∈ D, j.1 ∉ Y.support)
    {Z : (↥Y.support × Fin 2) → Channel.Field → ℝ} (hz : ∀ j, Continuous (Z j))
    (hl : ∀ j, DependsOn (Z j) (U : Set Site)) (u v : (↥Y.support × Fin 2) → ℝ) (t : ℝ)
    (ht : curve Z u v t = input X Y) (i : ↥Y.support × Fin 2) :
    let F := fun J p => ∫ σ, Z i σ ∂(state ν X U J (D ∪ Y.read.toRight) A p).toMeasure
    (∫ p, more ν X U J P D A Z u v p t i ∂Magnetic.law ν X A) =
      ∫ p, (F (J ∪ P) p - F J p)^2 ∂Magnetic.law ν X A := by
  exact more_density_disjoint X Y hν hj hp hd ha hy
    (disjoint_left.mpr fun j hj hy' => he j hj (site_mem hy')) hz hl u v t ht i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
