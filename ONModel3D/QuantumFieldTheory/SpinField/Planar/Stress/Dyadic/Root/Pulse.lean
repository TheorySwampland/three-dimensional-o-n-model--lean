module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Total.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Uniform

/-!
# A common root estimate for fine Gaussian grids

At fixed height spacing the annular estimate has one decay rate for
all sufficiently fine grids. Absorbing the cubic factor into the
exponential before comparing the two grids gives power 37 in the
moment estimate. Only its prefactor depends on the subcell count.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory Filter Critical NonGaussian Scaling QFTInfra.Field.CorrelationFunction
open Critical.Interaction (Kernel)

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {F : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- The sparse score comparison fixes its constants before the fine
grid is selected. The physical length threshold may depend on that grid. -/
theorem Block.uniform_fixed (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hl : ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        Block.LocalEstimate ν k (Grid.Window.standard k hk) D m ξ) :
    ∃ D a P : ℝ, 0 < D ∧ 0 < a ∧ 1 ≤ P ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        Block.Uniform ν (Grid.Window.standard k hk) k D a P := by
  obtain ⟨ε,C,he⟩ := Probe.exceptions
  obtain ⟨ξ,hξ,hs⟩ := Block.sparseControl hν ht he.small
  obtain ⟨m,D,hm,hD,hDm,hk⟩ := hl ξ hξ
  refine ⟨D,Block.rate m,max 1 (Block.price C Block.additional),hD,
    Block.rate_pos (hD.trans_le hDm),le_max_left _ _,?_⟩
  filter_upwards [hk] with k h k₀
  exact Block.uniform_aux hν he hs hD hDm (by linarith only [hm]) (h k₀)

namespace Nets

/-- The depth and aperture may be chosen after the two exponents.
Both cubic polarizations and every admissible schedule use the same
original law and the same exponential rate. -/
theorem gaussian_fixed (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ F W K Δ)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) :
    ∃ α γ D a P c : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < D ∧ 0 < a ∧ 1 ≤ P ∧ 0 < c ∧
      (∃ B : ℝ, ∀ R ≥ B, ∀ T ≥ B, Rotation.Control ν R T) ∧ Planes ν α ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        Block.Uniform ν (Grid.Window.standard k hk) k D a P ∧
        ∃ H : ℝ, 0 < H ∧ ∀ A κ : ℝ, 1 < A → Parameters α κ → κ * A * 3 < 1 →
          RootBound ν (Grid.gaussian ν k hk D) (reportScale α κ) A 2040 γ c H 37 := by
  obtain ⟨D,a,P,hD,ha,hP,hu⟩ := Block.uniform_fixed hν ht
    (Pulse.localEstimate_of_limit hν ht hS h hA)
  obtain ⟨α,hα,hα',hp⟩ := Rotation.planeBound hν hS h
  obtain ⟨γ,c,hγ,hγ',hc,hb⟩ := rootBound hν ht
  have hr := Rotation.control hν hS h
  have ha' := half_pos (half_pos (half_pos ha))
  refine ⟨α,γ,D,a,P,_,hα,hα',hγ,hγ',hD,ha,hP,Heat.rate_pos (γ := γ) hc ha',hr,hp,?_⟩
  filter_upwards [hu] with k hk' hk
  let V := Grid.Window.standard k hk
  have hs := (hk' hk).exponential_sector ha
  have hχ := jointCoefficient_pos V k (by norm_num : (0:ℝ) ≤ 2 * 1)
  refine ⟨hk' hk,_,price_pos hk V (jointCoefficient k V (2 * 1)),?_⟩
  intro A κ hA' hpair hsize
  have hpos := zero_lt_one.trans hA'
  have he := estimates_of_sector (K := 2040) V (Grid.Window.standard_even k hk) hν
    hpair hk hpos hsize (half_pos ha) le_rfl le_rfl hr hp hs
  have hroot := hb hpair hk D hpos le_rfl ha' hχ.le he
  rw [show comparisonPower (0 + 37) = 37 by norm_num [comparisonPower]] at hroot
  exact hroot

theorem gaussian_of_average (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ F W K Δ)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) :
    ∃ α γ D : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧
      (∃ B : ℝ, ∀ R ≥ B, ∀ T ≥ B, Rotation.Control ν R T) ∧ Planes ν α ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        ∃ a P : ℝ, 0 < a ∧ 1 ≤ P ∧ Block.Uniform ν (Grid.Window.standard k hk) k D a P ∧
          ∀ A κ : ℝ, 1 < A → 1 < A * γ → Parameters α κ → κ * A * 3 < 1 →
            ∃ c H p : ℝ, 0 < c ∧ 0 < H ∧ 0 ≤ p ∧
              RootBound ν (Grid.gaussian ν k hk D) (reportScale α κ) A 2040 γ c H p := by
  obtain ⟨α,γ,D,a,P,c,hα,hα',hγ,hγ',hD,ha,hP,hc,hr,hp,hu⟩ :=
    gaussian_fixed hν ht hS h hA
  refine ⟨α,γ,D,hα,hα',hγ,hγ',hD,hr,hp,?_⟩
  filter_upwards [hu] with k h₀ hk
  obtain ⟨hU,H,hH,hb⟩ := h₀ hk
  exact ⟨a,P,ha,hP,hU,fun A κ hA' _ hpair hsize =>
    ⟨c,H,37,hc,hH,by norm_num,hb A κ hA' hpair hsize⟩⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
