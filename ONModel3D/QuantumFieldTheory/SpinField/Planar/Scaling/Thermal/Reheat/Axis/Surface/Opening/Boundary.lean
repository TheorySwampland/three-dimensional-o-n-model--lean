module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Boundary.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary
import Mathlib.Tactic.Linarith

/-! A compact field reading on a thermal limit can be recovered
from the two open sides of any null boundary. The common bound is
obtained from a single plateau on the original sequence of rows. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Boundary

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Planar.Recovery (location)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Block.Union.Boundary (Supported supported error_integral)
open scoped Topology

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2}
    {U : Set (Point 2)} {f : SpinTest 2}

theorem bound (hS : IsRawField S) (h : Reheat.Realization S b a z μ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SpinTest 2, Supported k f →
      Integrable (fun ω : Field 2 => (ω f)^2) μ.toMeasure ∧
        (∫ ω : Field 2, (ω f)^2 ∂μ.toMeasure) ≤ C * ∫ x, ‖f x‖^2 := by
  obtain ⟨D,hD,hb⟩ := h.boxBound hS
  let C := 2 * (cost k * D * 8)
  have hc := cost_pos k
  refine ⟨C,by unfold C; positivity,fun f hf => ?_⟩
  have hh := h.field.2 2 (fun _ => f)
  simp only [mixedMoment,Fin.prod_const] at hh
  refine ⟨hh.1,?_⟩
  have hs : HasCompactSupport (fun x => ‖f x‖^2) :=
    hf.compact.norm.comp_left (g := fun t : ℝ => t^2) (by simp)
  have ht := (Planar.Recovery.Block.Union.Boundary.Integral.riemann h.fine
    (f.continuous.norm.pow 2) hs).const_mul C
  refine le_of_tendsto_of_tendsto hh.2.2 ht ?_
  filter_upwards [hb] with i hi
  obtain ⟨hν,hz⟩ := hi
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    (lattice_scaled hS (fun _ => z i) (a i)).1.aemeasurable
    (show AEStronglyMeasurable (fun ω : Field 2 => (ω f)^2) _ from
      ((continuous_eval_const f).pow 2).aestronglyMeasurable)]
  exact energy (a := a i) (z := fun _ => z i) hν hS hD.le hz hf

theorem residual (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    (hf : HasCompactSupport ⇑f) {g : ℕ → SpinTest 2}
    (hg : ∀ n x, ‖g n x‖ ≤ 3 * ‖f x‖)
    (he : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop, g n x = 0) :
    (∀ n, Integrable (fun ω : Field 2 => (ω (g n))^2) μ.toMeasure) ∧
      Tendsto (fun n => ∫ ω : Field 2, (ω (g n))^2 ∂μ.toMeasure) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := supported hf
  obtain ⟨C,_,hc⟩ := bound hS h k
  have hd (n) := hc (g n) (hk.dominate (hg n))
  have ht := (error_integral hf hg he).const_mul C
  rw [mul_zero] at ht
  exact ⟨fun n => (hd n).1,
    squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => (hd n).2) ht⟩

theorem approximate (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    (ho : IsOpen U) (hf : volume (frontier U) = 0)
    (f : SpinTest 2) (hc : HasCompactSupport ⇑f) :
    ∃ Z : ℕ → Field 2 → ℝ,
      (∀ n, Measurable[info U ⊔ info (closure U)ᶜ] (Z n)) ∧
      (∀ n, Integrable (fun ω : Field 2 => (ω f - Z n ω)^2) μ.toMeasure) ∧
      Tendsto (fun n => ∫ ω : Field 2, (ω f - Z n ω)^2 ∂μ.toMeasure) atTop (𝓝 0) := by
  obtain ⟨g,hg,hg'⟩ := Planar.Recovery.Block.Union.Boundary.Mask.exhaust ho f
  obtain ⟨q,hq,hq'⟩ := Planar.Recovery.Block.Union.Boundary.Mask.exhaust (U := (closure U)ᶜ) isClosed_closure.isOpen_compl f
  let E := fun n => f - (g n + q n)
  have hb (n x) : ‖E n x‖ ≤ 3 * ‖f x‖ := by
    change ‖f x - (g n x + q n x)‖ ≤ _
    exact (norm_sub_le ..).trans (by
      linarith only [norm_add_le (g n x) (q n x),(hg n).2.2 x,(hq n).2.2 x])
  have he : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop, E n x = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hf] with x hx
    by_cases hu : x ∈ U
    · filter_upwards [hg' x hu] with n hn
      have hz : q n x = 0 := by
        by_contra h'
        exact (hq n).2.1 (subset_tsupport _ h') (subset_closure hu)
      change f x - (g n x + q n x) = 0
      rw [hn,hz,add_zero,sub_self]
    have ht : x ∈ (closure U)ᶜ :=
      fun hm => hx ⟨hm,fun hi => hu (interior_subset hi)⟩
    filter_upwards [hq' x ht] with n hn
    have hz : g n x = 0 := by
      by_contra h'
      exact hu ((hg n).2.1 (subset_tsupport _ h'))
    change f x - (g n x + q n x) = 0
    rw [hn,hz,zero_add,sub_self]
  refine ⟨fun n ω => ω (g n) + ω (q n),?_,?_⟩
  · intro n
    exact ((Planar.Recovery.Strong.Magnetic.evaluate (hg n).1 (hg n).2.1).mono le_sup_left le_rfl).add
      ((Planar.Recovery.Strong.Magnetic.evaluate (hq n).1 (hq n).2.1).mono le_sup_right le_rfl)
  simpa only [E,map_sub,map_add] using residual hS h hc hb he

theorem evaluate (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    (ho : IsOpen U) (hf : volume (frontier U) = 0)
    (f : SpinTest 2) (hc : HasCompactSupport ⇑f) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧
      (fun ω : Field 2 => ω f) =ᵐ[μ.toMeasure] Y :=
  Planar.Recovery.Block.Union.Boundary.Limit.reading hc (approximate hS h ho hf f hc)

theorem cylinder (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    (ho : IsOpen U) (hf : volume (frontier U) = 0)
    {X : Field 2 → ℝ} (hX : Planar.Recovery.Strong.Exterior.Cylinder Set.univ X) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧ X =ᵐ[μ.toMeasure] Y :=
  Planar.Recovery.Block.Union.Boundary.Limit.cylinder (approximate hS h ho hf) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Boundary
end
