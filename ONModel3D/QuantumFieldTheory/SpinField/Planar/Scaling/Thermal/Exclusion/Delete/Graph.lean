module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Finite

/-! The finite-volume deletion estimate. Every edge with an endpoint
outside the middle band keeps its critical coupling. The remaining
couplings may be weakened independently, including all the way to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open Filter MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Ring.Lattice (band graph graph_le)
open Ring.Endpoint (spin continuous_spin angles)
open Current (standardCurvature)
open XY.Current (internalBonds mem_internal)

variable {K R : ℕ} {Λ : Finset Site} {C b : ℝ}

def cost (C : ℝ) : ℝ := Real.exp (2 * (2 * (11 ^ 3 * (6 * C))))

theorem cost_pos (C : ℝ) : 0 < cost C := Real.exp_pos _

/-- The two whole regions are compared together, allowing a general
joint test. The interface is exactly the set of sites in the band. -/
theorem finite (hK : 1 ≤ K) (hR : 10 ≤ R) (hC : 0 ≤ C)
    (hi : standardCurvature (R / 5) ≤ C) (ho : standardCurvature (K * R / 5) ≤ C)
    (J : ↥(internalBonds Λ) → ℝ) (hn : 0 ≤ J) (hle : ∀ e, J e ≤ betaChi)
    (he : ∀ e, e.val ∉ internalBonds (band K R) → J e = betaChi)
    {F : (↥Λ → Circle) → ℝ} (hf : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (hd : ∀ z w, (∀ x ∈ region Λ (observed Λ K R), z x = w x) → F z = F w) :
    average (graphWeight (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi)) F ≤
      cost C * average (graphWeight (Angle.start Λ) (Angle.stop Λ) J) F := by
  have hs := disjoint hK (by omega : 1 ≤ R) Λ
  have hdis := region_disjoint (Ω := Λ) hs
  have hsep : Separates (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi) J
      (region Λ (observed Λ K R)) (region Λ (band K R))ᶜ (region Λ (band K R)) := by
    refine ⟨fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hx),
      disjoint_compl_left, hn, hle, fun _ _ => by simp, ?_⟩
    intro e hx
    apply he e
    intro hm
    obtain ⟨ha, hb⟩ := mem_internal.mp hm
    rcases hx with h | h
    · exact Finset.mem_compl.mp h (mem_region.mpr ha)
    · exact Finset.mem_compl.mp h (mem_region.mpr hb)
  refine average_upper hsep (cost_pos C) ?_ hf hp hd
  apply Angle.pinBound_of_cross hn hdis
  intro t ht
  rw [Angle.pinField_region, Angle.pinField_region]
  exact (Angle.cross_mono (Angle.start Λ) (Angle.stop Λ) (J' := fun _ => betaChi) hn hle
    (Angle.supported_nonneg _ _ ht.le) (Angle.supported_nonneg _ _ ht.le)
    le_rfl le_rfl (Angle.supported_disjoint t (Finset.disjoint_left.mp hs))).trans
      (two_collars hK hR hC hi ho Λ t ht)

private theorem integral_graph (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b)
    (F : (↥Λ → Circle) → ℝ) :
    (∫ z, F z ∂(angles (graph Λ K R hb)).toMeasure) =
      average (graphWeight (Angle.start Λ) (Angle.stop Λ) (graph Λ K R hb).coupling) F := by
  rw [graphWeight_eq]
  exact FixedCenter.Four.Word.integral_law _ _ F

/-- Exhaust the critical volumes and the volumes carrying exactly the
same middle-band perturbation. Spins outside each volume are frozen
at a common value, so this includes tests on infinitely many sites. -/
theorem continuous_estimate (hK : 1 ≤ K) (hR : 10 ≤ R) (hC : 0 ≤ C)
    (hi : standardCurvature (R / 5) ≤ C) (ho : standardCurvature (K * R / 5) ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) {F : SpinConfiguration 2 → ℝ}
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (hd : DependsOn F (ends K R)) :
    (∫ σ, F σ ∂(Ring.Lattice.state K R betaChi).toMeasure) ≤
      cost C * ∫ σ, F σ ∂(Ring.Lattice.state K R b).toMeasure := by
  refine le_of_tendsto_of_tendsto (Ring.Lattice.tendsto_average K R betaChi_pos.le hf)
    ((Ring.Lattice.tendsto_average K R hb hf).const_mul _) (.of_forall fun Λ => ?_)
  have hJ : (graph Λ K R betaChi_pos.le).coupling = fun _ => betaChi := by
    funext e
    simp [graph, Ring.Lattice.coupling]
  dsimp only
  rw [integral_graph, integral_graph, hJ]
  refine finite hK hR hC hi ho _ (graph Λ K R hb).nonneg (graph_le Λ K R hb hb')
    (fun _ hx => ite_eq_right hx) (hf.comp (continuous_spin Λ)) (fun _ => hp _) ?_
  intro z w h
  apply hd
  intro x hx
  by_cases hx' : x ∈ Λ
  · have he := h ⟨x, hx'⟩ (mem_region.mpr ((mem_observed hx').mpr hx))
    simp only [spin, fillRegion, dite_eq_left hx']
    exact congrArg XY.point.symm he
  · simp only [spin, fillRegion, dite_eq_right hx']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
