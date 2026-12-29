module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Seal.Balance

/-! The retained density divided by the collar density factors
into an inner and an outer function. Only the already observed
plane coordinates are allowed to occur on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Surface (InRegion inRegion_of_gibbs updates_iff)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2
local notation "Law" => ProbabilityMeasure (SpinConfiguration 2)

variable {ν π : Law} {A B D : Finset Site}

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {o : Site} {t h m : ℕ} {Y : Finset Site}

local notation "I" => core o t
local notation "J" => planeRecord o t
local notation "U" => wall o (8*t)
local notation "W" => wall o (24*t)
local notation "M" => hidden o t
local notation "D₀" => ring o t
local notation "V" => exteriorRecord o t h m Y
local notation "π₀" => Recovery.Block.Compact.Cut.law (collar o t)

theorem bounded_cont {F : Ω → ℝ} (hf : Continuous F) : Bounded F := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable,C,fun x => (Real.norm_eq_abs _).symm.trans_le (hC x (Set.mem_univ _))⟩

theorem reciprocal_bounded (π : Law) (S : Finset Site) :
    Bounded (fun σ => (density π S σ)⁻¹) :=
  bounded_cont ((density_cont π S).inv₀ (fun σ => (density_pos π S σ).ne'))

theorem sealed_factors (hν : IsFreeBoundaryState betaChi ν) (a : PhysicalRegion o t)
    (r : RecordRegion o t h m Y)
    (he : ∀ σ, density π₀ (zone o t) σ * density π₀ D₀ σ =
      density π₀ (D₀ ∪ U) σ * density π₀ (D₀ ∪ W) σ) :
    ∃ u v : Ω → ℝ, Bounded u ∧ Bounded v ∧
      DependsOn u ((I ∪ J : Finset Site) : Set Site) ∧ DependsOn v (V : Set Site) ∧
      ∀ σ, density ν (I ∪ V) σ / density π₀ (J ∪ W ∪ U) σ = u σ * v σ := by
  let c (S : Finset Site) (σ : Ω) := density π₀ S (frozen M σ)
  let u (σ : Ω) := frozenKernel I M σ * c D₀ σ / c (D₀ ∪ U) σ
  let v (σ : Ω) := density ν (V ∪ M) (frozen M σ) / c (D₀ ∪ W) σ
  have hc (S) : Continuous (c S) := (density_cont π₀ S).comp (frozen_cont M)
  have hp (S σ) : 0 < c S σ := density_pos ..
  have h₁ : D₀ ⊆ I ∪ J ∪ M := by
    rw [a.ring_eq]
    exact union_subset_union subset_union_right (Subset.refl _)
  have h₂ : D₀ ∪ U ⊆ I ∪ J ∪ M :=
    union_subset h₁ ((a.inner_inside.trans subset_union_left).trans subset_union_left)
  have h₃ : D₀ ∪ W ⊆ V ∪ M := by
    rw [a.ring_eq]
    exact union_subset (union_subset_union r.plane_inside (Subset.refl _))
      (r.outer_inside.trans subset_union_left)
  have hu : Continuous u :=
    ((frozenKernel_cont I M).mul (hc D₀)).div (hc (D₀ ∪ U)) (fun x => (hp _ x).ne')
  have hv : Continuous v :=
    ((density_cont ν (V ∪ M)).comp (frozen_cont M)).div (hc (D₀ ∪ W)) (fun x => (hp _ x).ne')
  refine ⟨u,v,bounded_cont hu,bounded_cont hv,?_,?_,?_⟩
  · have hk : neighborhood I ⊆ I ∪ (J ∪ M) := by rw [← a.ring_eq]; exact a.core_neighbors
    intro σ τ h
    exact congrArg₂ (· / ·) (congrArg₂ (· * ·) (frozenKernel_depends hk h)
      (frozen_depends (density_depends π₀ _) h₁ h))
      (frozen_depends (density_depends π₀ _) h₂ h)
  · intro σ τ h
    exact congrArg₂ (· / ·)
      (frozen_depends (density_depends ν (V ∪ M)) (D := M) (S := V) (Subset.refl _) h)
      (frozen_depends (density_depends π₀ _) h₃ h)
  intro σ
  rw [seal_balance a r hν]
  have hh : c (zone o t) σ * c D₀ σ = c (D₀ ∪ U) σ * c (D₀ ∪ W) σ := he (frozen M σ)
  change frozenKernel I M σ * density ν (V ∪ M) (frozen M σ) / c (zone o t) σ = _
  unfold u v
  rw [div_mul_div_comm,← hh,mul_right_comm (frozenKernel I M σ) (c D₀ σ),
    mul_div_mul_right _ _ (hp D₀ σ).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
