module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Parameters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Spacing

/-! The height shift is fixed relative to the block multiplier, so the
price of both families of shells is paid before the mesh is refined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal
open Filter

namespace Band

variable {ν : Grid.Law} {M ξ m : ℝ} {δ : ℕ → ℝ}

open Critical.Interaction hiding radius
open Scaling.Thermal

variable {η c C : ℝ}

theorem Obtains.local_regular (h : Obtains ν maxWeight margin)
    (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) c R)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hr : ResidualFamily ν)
    (hξ : 0 < ξ) :
    ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        LocalEstimate ν k (Grid.Window.standard k hk) D m ξ := by
  let limit (n : ℕ) := max (100 / margin n) (max (2 * (2 / c⁻¹)^2) (9 * slidingConstant))
  obtain ⟨n,m,ε,hm,hu,hε,hp,ho⟩ :=
    parameters hA maxWeight_ge margin_pos costRadius limit hξ
  obtain ⟨hn,hv⟩ := max_le_iff.mp hu
  obtain ⟨hl,hh⟩ := max_le_iff.mp hv
  have hm' : 0 < m := by linarith
  have hd := spacing_pos n hm'
  have hdm := spacing_le n hm'
  refine ⟨m,spacing n m,hm,hd,hdm,?_⟩
  filter_upwards [hr m (spacing n m) ε hm hd hdm hε] with k ht hk
  filter_upwards [ht hk,ho] with ℓ hℓ hB
  intro I _ N hNk hND r ω b hb
  have hr' := hℓ (I := I) N hNk hND r ω b hb
  subst ℓ
  intro L j A y v hP w hw J hJ
  have hs := space_of_spacing hP.comparable b hm hn hND
  obtain ⟨hlo,hup⟩ := actual_dose_regular hν hη hc hg hm hl hh N b
  have he := h N (Grid.Window.standard k hk) r ω b j A y L v w J n m ε
    hP hJ (block_large hm (N.length_four b)) (by linarith) rfl hs.positive
    hs.lengths hs.large hs.small hlo hup hB (hr' j A y v hP w hw J hJ)
  rw [hND,radius_eq n hm'] at he
  exact Height.Distance.mean_le hξ.le (he.trans hp)

theorem Obtains.local_growth (h : Obtains ν maxWeight margin)
    (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hc : 0 < c)
    (hg : Reheat.Growth η c C)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hr : ResidualFamily ν)
    (hξ : 0 < ξ) :
    ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        LocalEstimate ν k (Grid.Window.standard k hk) D m ξ :=
  h.local_regular hν hη (inv_pos.mpr hc) (regular_of_growth hν hc hg) hA hr hξ

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
