module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Reset.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Reset.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

/-! Combine the two physical cuts, the one-colour comparison and
the fair-sign estimate. The constant is uniform over all detector
scores and all four choices of the reset label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Wall (Detector vacuum)
open Delete (observe)

variable {B K n : ℕ} {p : Wall.Pair} {M : ℝ} {e : Bool}

theorem reset_bound (ht : Current.BoundedTwist) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ {B K n t L : ℕ} {p : Wall.Pair} {e : Bool},
      Geometry p B K n → 64*t ≤ L → active B K n e ⊆ box L \ box (8*t) →
      Trim.Support p t L → Trim.cost p t L ≤ M → ∀ D : Detector, ∀ k,
      (source p).real (D.error Prod.fst ((observe p B K n).record e) (scale B K e) n k) ≤
        C * vacuum.real (D.high (scale B K e) n) := by
  obtain ⟨C,hC,hcut⟩ := Trim.bond ht
  obtain ⟨U,hU,hrestore⟩ := Delete.return_bound ht
  refine ⟨C * M * U * 4, by positivity, ?_⟩
  intro B K n t L p e hg hL ha hs hm D k
  let A := active B K n e
  let E := Reset.event A D k (scale B K e) n
  have hA := Delete.sites_subset hg e
  have he : Delete.Uncolored A k.1 E := Reset.uncolored hA D k
  have hw : D.error Prod.fst ((observe p B K n).record e) (scale B K e) n k ≤ᵐ[source p] E := by
    filter_upwards [coherent p] with ω hω
    exact Reset.error_subset hω (Reset.away hg e)
  have hd := hcut hs (he.local_event.mono (Finset.coe_subset.mpr ha))
  have hr : (Trim.raw t L).toMeasure.real E ≤ U * plain.toMeasure.real E :=
    hrestore hs.positive hL ha he
  have h₀ := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hw)).trans hd
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le) hr
    measureReal_nonneg (mul_pos hC hM).le
  refine h₀.trans (h₁.trans ?_)
  rw [mul_assoc (C*M*U),mul_assoc (C*M)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Reset.fair hA D k) hU.le) (mul_pos hC hM).le

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}

theorem comparison (ht : Current.BoundedTwist)
    (hg : ∀ᶠ i in l, Geometry (P i) B K (N i))
    (hr : ∃ M > (0:ℝ), ∀ᶠ i in l, ∃ t L : ℕ, 1 ≤ t ∧ 64*t ≤ L ∧
      active B K (N i) e ⊆ box L \ box (8*t) ∧ Trim.Support (P i) t L ∧
      Trim.cost (P i) t L ≤ M) :
    ∃ C > (0 : ℝ), ∀ᶠ i in l, ∀ D : Detector, ∀ k,
      (source (P i)).real (D.error Prod.fst ((observe (P i) B K (N i)).record e)
        (scale B K e) (N i) k) ≤ C * vacuum.real (D.high (scale B K e) (N i)) := by
  obtain ⟨M,hM,h⟩ := hr
  obtain ⟨C,hC,hbound⟩ := reset_bound ht hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,h] with i hi hr
  obtain ⟨_,_,_,hL,ha,hs,hm⟩ := hr
  exact hbound hi hL ha hs hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
