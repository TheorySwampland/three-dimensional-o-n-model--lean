module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Couplings kept on a subset of sites and the cost of removing a ball, at
every coupling below the critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Hole

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Hole
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open Angle LayerBridge.Twist
open XY.Current (internalBonds internalLift mem_internal)

variable {β : ℝ}

variable {Ω D S T : Finset Site} {C : ℝ} {r : ℕ}

def kept (β : ℝ) (Ω D : Finset Site) (e : ↥(internalBonds Ω)) : ℝ :=
  XY.freeCoupling β D Ω (internalLift (Finset.Subset.refl Ω) e)

theorem kept_full (Ω : Finset Site) : kept β Ω Ω = fun _ => β := by
  funext e
  exact ite_eq_left (mem_internal.mp e.property)

theorem kept_nonneg [Coupling β] (Ω D : Finset Site) : 0 ≤ kept β Ω D :=
  fun _ => XY.freeCoupling_nonneg (coupling_pos β).le _ _ _

theorem kept_le [Coupling β] (Ω D : Finset Site) : kept β Ω D ≤ fun _ => β := by
  intro e
  unfold kept XY.freeCoupling
  split
  · exact le_rfl
  · exact (coupling_pos β).le

theorem kept_weight (o : ↥Ω) (h : D ⊆ Ω) :
    graphWeight (start Ω) (stop Ω) (kept β Ω D) = induced β o D := by
  funext z
  rw [induced, graphWeight, graphWeight]
  apply congrArg Real.exp
  let f := internalLift (Finset.Subset.refl Ω)
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro e he
    have hx : ¬ (e.val.1 ∈ D ∧ target e.val ∈ D) := fun hm =>
      he ⟨⟨e.val, mem_internal.mpr ⟨h hm.1, h hm.2⟩⟩, rfl⟩
    rw [XY.freeCoupling, ite_eq_right hx, zero_mul]
  · intro e
    obtain ⟨hx, hy⟩ := mem_internal.mp e.property
    change _ = kept β Ω D e * XY.re (z (index o e.val.1) / z (index o (target e.val)))
    rw [index, index, dite_eq_left hx, dite_eq_left hy]
    rfl

theorem kept_cut (Ω : Finset Site) (r : ℕ) (e : ↥(internalBonds Ω))
    (he : kept β Ω (Ω \ box r) e ≠ β) :
    start Ω e ∈ region Ω (box (r + 1)) ∧ stop Ω e ∈ region Ω (box (r + 1)) := by
  obtain ⟨hx, hy⟩ := mem_internal.mp e.property
  have hu : e.val ∈ incidentBonds (box r) := by
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.mp (mt mem_incident.mpr hn)
    exact he (ite_eq_left ⟨Finset.mem_sdiff.mpr ⟨hx, ha⟩, Finset.mem_sdiff.mpr ⟨hy, hb⟩⟩)
  exact ⟨mem_region.mpr (Critical.Activation.neighborhood_box _ (endpoints_mem hu).1),
    mem_region.mpr (Critical.Activation.neighborhood_box _ (endpoints_mem hu).2)⟩

theorem kept_cross [Coupling β] (hd : Disjoint S T) (hc : UniformCross Ω S T C) (D : Finset Site)
    (t : ℝ) (ht : 0 < t) :
    cross (start Ω) (stop Ω) (kept β Ω D) (pinField (region Ω S) t) (pinField
        (region Ω T) t) ≤ C := by
  rw [pinField_region, pinField_region]
  exact (cross_mono _ _ (kept_nonneg _ _) ((kept_le (β := β) _ _).trans fun _ => coupling_le β)
    (supported_nonneg _ _ ht.le) (supported_nonneg _ _ ht.le) le_rfl le_rfl
    (supported_disjoint t (fun _ hx => Finset.disjoint_left.mp hd hx))).trans (hc t ht)

theorem kept_marginal [Coupling β] (o : ↥Ω) (hd : Disjoint S (box (r + 1)))
    (hc : UniformCross Ω S (box (r + 1)) C) (hC : C ≤ 1 / 4) (a : ↥Ω → Circle) :
    marginal (region Ω S) (induced β o Ω) a ≤
      (1 + 8 * C ^ 2) * marginal (region Ω S) (induced β o (Ω \ box r)) a := by
  rw [← kept_weight o (Finset.Subset.refl Ω), kept_full, ← kept_weight o Finset.sdiff_subset]
  exact Tube.marginal_upper_small (region_disjoint hd) (kept_nonneg (β := β) _ _) (kept_le
      (β := β) _ _)
    (kept_cut _ _) (kept_cross (β := β) hd hc _) hC a

theorem kept_comparison [Coupling β] (o : ↥Ω) (hs : S ⊆ Ω) (hd : Disjoint S (box (r + 1)))
    (hc : UniformCross Ω S (box (r + 1)) C) (hC : C ≤ 1 / 4)
    {F : Observable} (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hl : DependsOn F (S : Set Site)) :
    (∫ σ, F σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure) ≤
      (1 + 8 * C ^ 2) * ∫ σ, F σ ∂(volumeLaw β (Ω \ box r) 0 (exterior 0)).toMeasure := by
  have ht : S ⊆ Ω \ box r := fun _ h =>
    Finset.mem_sdiff.mpr ⟨hs h, fun hx => Finset.disjoint_left.mp hd h
      (box_le_box (Nat.le_succ _) hx)⟩
  have hw (D : Finset Site) : Continuous (induced β o D) := continuous_graphWeight _ _ _
  have h₁ := continuous_sample (Ω := Ω) hf
  have h₂ := sample_depends hs hl
  rw [← average_induced β o (Finset.Subset.refl _) hf (hl.mono (Finset.coe_subset.mpr hs)),
    ← average_induced β o Finset.sdiff_subset hf (hl.mono (Finset.coe_subset.mpr ht)),
    ← integral_marginal (hw _) h₁ h₂, ← integral_marginal (hw _) h₁ h₂]
  exact compare_integrals (continuous_marginal _ (hw _)) (continuous_marginal _ (hw _))
    h₁ (fun _ => hp _) (kept_marginal o hd hc hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Hole
end
