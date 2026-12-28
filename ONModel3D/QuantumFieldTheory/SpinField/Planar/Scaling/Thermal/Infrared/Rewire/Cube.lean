module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Place the angular and free-volume descriptions of a deleted cube on
the same finite graph. Internal bonds implement the two-colour experiment,
while the pinning estimate uses all incident bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Angle (start stop)
open Exclusion.Delete.Single (mean)
open XY.Current (internalBonds mem_internal internalLift internalSplit outsideBonds)

variable {β : ℝ} {Ω D S T : Finset Site} {F : SpinConfiguration 2 → ℝ}

/-- A free graph on the retained vertices, extended by independent spins. -/
def live (β : ℝ) (D : Finset Site) (e : LatticeBond) : ℝ :=
  if e ∈ internalBonds D then β else 0

theorem live_eq (β : ℝ) (h : S ⊆ D) {e : LatticeBond} (he : e ∈ internalBonds S) :
    live β D e = β := ite_eq_left (XY.Current.internal_mono h he)

private theorem first_eq (o : ↥Ω) (e : ↥(internalBonds Ω)) :
    WallGate.first o (internalLift (Finset.Subset.refl Ω) e) = start Ω e :=
  dite_eq_left (mem_internal.mp e.property).1

private theorem last_eq (o : ↥Ω) (e : ↥(internalBonds Ω)) :
    last o (internalLift (Finset.Subset.refl Ω) e) = stop Ω e :=
  dite_eq_left (mem_internal.mp e.property).2

theorem field_eq (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω) :
    Exclusion.Delete.Single.field Ω (live β D) = induced β o D := by
  funext z
  let q (e : ↥(incidentBonds Ω)) :=
    XY.freeCoupling β D Ω e * XY.re (z (WallGate.first o e) / z (last o e))
  let i := internalSplit (Finset.Subset.refl Ω)
  have he : (∑ e, q e) = ∑ e, q (i e) := (Equiv.sum_comp i q).symm
  have hz (e : ↥(outsideBonds Ω Ω)) : q (i (.inr e)) = 0 := by
    have hn : ¬ (e.val.1 ∈ D ∧ target e.val ∈ D) :=
      fun hu => (Finset.mem_sdiff.mp e.property).2 (XY.Current.internal_mono h (mem_internal.mpr hu))
    have hv : XY.freeCoupling β D Ω (i (.inr e)) = 0 := ite_eq_right hn
    exact (congrArg (· * _) hv).trans (zero_mul _)
  simp only [Fintype.sum_sum_type, hz, Finset.sum_const_zero, add_zero] at he
  change Real.exp _ = Real.exp (∑ e, q e)
  rw [he]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [q]
  rw [show i (.inl e) = internalLift (Finset.Subset.refl Ω) e from rfl,
    first_eq, last_eq]
  exact congrArg (· * _) (if_congr mem_internal rfl rfl)

theorem field_full (β : ℝ) (o : ↥Ω) :
    Exclusion.Delete.Single.field Ω (fun _ => β) = induced β o Ω := by
  rw [← field_eq β o (Finset.Subset.refl _)]
  have he : (fun _ : ↥(internalBonds Ω) => β) = fun e => live β Ω e.val :=
    funext fun e => (live_eq β (Finset.Subset.refl _) e.property).symm
  exact congrArg (LayerBridge.Twist.graphWeight (start Ω) (stop Ω)) he

theorem mean_eq (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω)
    (hf : Continuous F) (hd : DependsOn F (D : Set Site)) :
    mean Ω (live β D) F = ∫ σ, F σ ∂(XY.freeLaw β D).toMeasure := by
  rw [mean, field_eq β o h]
  simp only [Ring.Endpoint.spin, XY.freeLaw, Stress.Fixed.Construction.ContactGrid.aligned_exterior]
  exact average_induced β o h hf hd

theorem mean_full (β : ℝ) (o : ↥Ω)
    (hf : Continuous F) (hd : DependsOn F (Ω : Set Site)) :
    mean Ω (fun _ => β) F = ∫ σ, F σ ∂(XY.freeLaw β Ω).toMeasure := by
  rw [mean, field_full β o]
  simp only [Ring.Endpoint.spin, XY.freeLaw, Stress.Fixed.Construction.ContactGrid.aligned_exterior]
  exact average_induced β o (Finset.Subset.refl _) hf hd

/-- Restrict the one-component cut to internal bonds. -/
theorem separates (hβ : 0 ≤ β)
    (h : Family Ω (fun _ : Unit => D) (fun _ => S) (fun _ => T)) :
    LayerBridge.Twist.Separates (start Ω) (stop Ω) (fun _ => β) (fun e => live β D e.val)
      (region Ω S) (region Ω (D \ T)) (region Ω T) := by
  refine ⟨region_mono (fun _ hx => Finset.mem_sdiff.mpr ⟨h.observed () hx,
    Finset.disjoint_left.mp (h.disjoint ()) hx⟩),
    region_disjoint (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy),
    fun _ => ite_nonneg hβ le_rfl, fun e => ?_, ?_, ?_⟩
  · unfold live
    split
    · exact le_rfl
    · exact hβ
  · intro e he
    have hm : e.val ∈ internalBonds D := Classical.byContradiction fun hn => he (ite_eq_right hn)
    obtain ⟨hx, hy⟩ := mem_internal.mp hm
    have hu {x : ↥Ω} (hx : x.val ∈ D) : x ∈ region Ω (D \ T) ∪ region Ω T := by
      by_cases ht : x.val ∈ T <;> simp [hx, ht]
    exact ⟨hu hx, hu hy⟩
  · intro e he
    have hh : e.val ∈ incidentBonds (D \ T) :=
      mem_incident.mpr (he.imp mem_region.mp mem_region.mp)
    obtain ⟨hx, hy⟩ := mem_internal.mp e.property
    exact ite_eq_left (mem_internal.mpr
      ⟨h.inside () (Finset.mem_inter.mpr ⟨(endpoints_mem hh).1, hx⟩),
        h.inside () (Finset.mem_inter.mpr ⟨(endpoints_mem hh).2, hy⟩)⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire
end
