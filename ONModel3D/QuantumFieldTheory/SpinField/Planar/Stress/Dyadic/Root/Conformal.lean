module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Moment

/-! Fully coupled choice of angular aperture and reverse moment
exponent at the specified scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical NonGaussian Filter Scaling QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius

namespace Nets

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {F : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {a d D q : ℝ} {k : ℕ}

theorem gaussian_of_conformal (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ F W K Δ)
    (hk : 4 ≤ (k : ℝ)) (ha : 0 < a) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (hsec : SectorBound ν (Grid.Window.standard k hk) k d a D q) :
    ∃ α γ : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ A κ : ℝ, 1 < A → 1 < A * γ →
      Parameters α κ → κ * A * 3 < 1 → ∃ c H p : ℝ, 0 < c ∧ 0 < H ∧ 0 ≤ p ∧
        RootBound ν (Grid.gaussian ν k hk d) (reportScale α κ) A 2040 γ c H p := by
  obtain ⟨α,hα,hα',hp⟩ := Rotation.planeBound hν hS h
  obtain ⟨γ,hγ,hγ',hb⟩ := gaussian_bound hν ht hk ha hD hq
    (Rotation.control hν hS h) hp hsec
  exact ⟨α,γ,hα,hα',hγ,hγ',hb⟩

/-- The local criterion is tested at one block scale. All later choices
of report width, private height range and aperture keep the same magnetic
law and the same exponents for the angular and reverse estimates. -/
theorem gaussian_of_local (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ F W K Δ) :
    ∃ ξ α γ : ℝ, 0 < ξ ∧ 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      (∃ B : ℝ, ∀ R ≥ B, ∀ T ≥ B, Rotation.Control ν R T) ∧ Planes ν α ∧
      ∀ {k : ℕ} (hk : 4 ≤ (k : ℝ)) {d m : ℝ}, 0 < d → d ≤ m → 20 ≤ m →
        Block.LocalEstimate ν k (Grid.Window.standard k hk) d m ξ →
        ∃ a P : ℝ, 0 < a ∧ 1 ≤ P ∧ Block.Uniform ν (Grid.Window.standard k hk) k d a P ∧
          ∀ A κ : ℝ, 1 < A → 1 < A * γ → Parameters α κ → κ * A * 3 < 1 →
            ∃ c H p : ℝ, 0 < c ∧ 0 < H ∧ 0 ≤ p ∧
              RootBound ν (Grid.gaussian ν k hk d) (reportScale α κ) A 2040 γ c H p := by
  obtain ⟨ξ,hξ,hu⟩ := Block.uniform hν ht
  obtain ⟨α,hα,hα',hplane⟩ := Rotation.planeBound hν hS h
  obtain ⟨γ,c,hγ,hγ',hc,hb⟩ := rootBound hν ht
  refine ⟨ξ,α,γ,hξ,hα,hα',hγ,hγ',Rotation.control hν hS h,hplane,?_⟩
  intro k hk d m hd hdm hm hl
  obtain ⟨a,P,ha,hP,hU,hsec⟩ := hu hd hdm hm hl
  refine ⟨a,P,ha,hP,hU,?_⟩
  intro A κ hA _ hp hsize
  let V := Grid.Window.standard k hk
  have ha' := zero_lt_one.trans hA
  have he := estimates_of_sector (K := 2040) V (Grid.Window.standard_even k hk) hν
    hp hk ha' hsize ha hP (by norm_num : (0:ℝ) ≤ 3) (Rotation.control hν hS h) hplane hsec
  have hχ := jointCoefficient_pos V k (by positivity : 0 ≤ 2 * P)
  have hh := hb hp hk d ha' le_rfl (half_pos (half_pos ha)) hχ.le he
  exact ⟨_,_,_,Heat.rate_pos hc (half_pos (half_pos ha)),price_pos hk V _,
    le_trans (by norm_num : (0:ℝ) ≤ 27) (le_max_left _ _),hh⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
