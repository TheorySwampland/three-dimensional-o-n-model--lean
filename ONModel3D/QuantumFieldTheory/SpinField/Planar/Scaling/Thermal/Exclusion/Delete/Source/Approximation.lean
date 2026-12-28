module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pass from finite continuous tests to an arbitrary continuous
exterior source, and from continuous wall tests to wall events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing mem_crossing)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Visible.Cut (boundary)
open Wall (vacuum)
open scoped Topology

private theorem tendsto_test (X : Wall.Observable) {R : ℝ} {F : SpinConfiguration 2 → ℝ}
    {f : ℕ → SpinConfiguration 2 → ℝ} (hc : ∀ m, Continuous (f m))
    (hb : ∀ m σ, |f m σ| ≤ R)
    (hl : ∀ᵐ σ ∂vacuum, Tendsto (fun m => f m σ) atTop (𝓝 (F σ))) :
    Tendsto (fun m => ∫ σ, X σ * f m σ ∂vacuum) atTop
      (𝓝 (∫ σ, X σ * F σ ∂vacuum)) := by
  refine tendsto_integral_of_dominated_convergence (fun σ => ‖X σ‖ * R)
    (fun m => (X.continuous.mul (hc m)).aestronglyMeasurable)
    ((Wall.integrable X).norm.mul_const R) ?_ ?_
  · exact fun m => .of_forall fun σ => by
      rw [norm_mul, Real.norm_eq_abs (f m σ)]
      exact mul_le_mul_of_nonneg_left (hb m σ) (norm_nonneg _)
  · exact hl.mono fun σ h => h.const_mul (X σ)

theorem wall_event {S : Set Site} {a C : ℝ} {X Y : Wall.Observable}
    (h : ∀ H : Wall.Observable, DependsOn H S → (∀ σ, 0 ≤ H σ) →
      a * (∫ σ, X σ * H σ ∂vacuum) ≤ C * ∫ σ, Y σ * H σ ∂vacuum)
    (E : Set (SpinConfiguration 2)) (he : MeasurableSet[CenterPlane.observed 2 S] E) :
    a * (∫ σ in E, X σ ∂vacuum) ≤ C * ∫ σ in E, Y σ ∂vacuum := by
  let F : SpinConfiguration 2 → ℝ := E.indicator (fun _ => 1)
  have hb : Stress.Fixed.IsBoundedObservable F := by
    refine ⟨measurable_const.indicator he.1, 1, fun σ => ?_⟩
    by_cases hx : σ ∈ E <;> simp [F,hx]
  have hd : DependsOn F S :=
    CenterPlane.dependsOn_of_observed (measurable_const.indicator he)
  obtain ⟨R,g,hc,hs,hr,hl,_⟩ := approx (XY.freeState betaChi) (XY.freeState betaChi) hb hd
  have hu (Z : Wall.Observable) : Tendsto (fun m => ∫ σ, Z σ * |g m σ| ∂vacuum) atTop
      (𝓝 (∫ σ in E, Z σ ∂vacuum)) := by
    have hh := tendsto_test Z (f := fun m σ => |g m σ|) (F := fun σ => |F σ|)
      (fun m => (hc m).abs) (fun m σ => (abs_abs _).trans_le (hr m σ))
      (hl.mono fun _ h => h.abs)
    have he' : (fun σ => Z σ * |F σ|) = E.indicator (⇑Z) := by
      funext σ
      by_cases hx : σ ∈ E <;> simp [F,hx]
    rw [he', integral_indicator he.1] at hh
    exact hh
  refine le_of_tendsto_of_tendsto' ((hu X).const_mul _) ((hu Y).const_mul _) fun m => ?_
  exact h ⟨_,(hc m).abs⟩ (fun _ _ he' => congrArg abs (hs m he')) (fun _ => abs_nonneg _)

private theorem reset_limit (σ : SpinConfiguration 2) :
    Tendsto (fun m => reset (box m : Set Site) σ) atTop (𝓝 σ) := by
  classical
  refine tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_subset_box {x}] with m hm
  have hx : x ∈ (box m : Set Site) := hm (Finset.mem_singleton_self _)
  simp [reset,hx]


/-- The exterior reading need not have finite support. -/
theorem joint (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {r : ℕ}, 4 ≤ r → ∀ X H : Wall.Observable,
      DependsOn X (box (r / 2) : Set Site) → DependsOn H (far r) →
      (∀ σ, 0 ≤ X σ) → (∀ σ, 0 ≤ H σ) →
      (∫ σ, X σ * H σ ∂vacuum) ≤ C * (∫ σ, X σ ∂free r) * ∫ σ, density r σ * H σ ∂vacuum := by
  classical
  obtain ⟨C,hC,h⟩ := finite ht
  refine ⟨C,hC,?_⟩
  intro r hr X H hx hh hX hH
  let G (m : ℕ) : Wall.Observable :=
    ⟨_, H.continuous.comp (reset_continuous (box m : Set Site))⟩
  let T (m : ℕ) := (box m).filter fun x => x ∈ far r
  have hs (m) : DependsOn (G m) (T m : Set Site) := by
    intro σ τ he
    apply hh
    intro x hfar
    by_cases hb : x ∈ (box m : Set Site)
    · simp only [reset, ite_eq_left hb, he x (Finset.mem_filter.mpr ⟨hb,hfar⟩)]
    · simp only [reset, ite_eq_right hb]
  have hl (Z : Wall.Observable) : Tendsto (fun m => ∫ σ, Z σ * G m σ ∂vacuum) atTop
      (𝓝 (∫ σ, Z σ * H σ ∂vacuum)) :=
    tendsto_test Z (f := fun m => G m) (fun m => (G m).continuous)
      (fun _ _ => (Real.norm_eq_abs _).symm.trans_le (H.norm_coe_le_norm _))
      (.of_forall fun σ => (H.continuous.tendsto _).comp (reset_limit σ))
  exact le_of_tendsto_of_tendsto' (hl X) ((hl (density r)).const_mul _) fun m =>
    h (T := T m) hr (fun _ hu => (Finset.mem_filter.mp hu).2)
      X (G m) hx (hs m) hX (fun _ => hH _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
end
