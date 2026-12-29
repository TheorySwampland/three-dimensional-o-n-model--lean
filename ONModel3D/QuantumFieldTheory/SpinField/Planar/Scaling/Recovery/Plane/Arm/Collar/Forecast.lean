module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
import Mathlib.Tactic.Linarith

/-! The finite forecasts of a magnetic reading on the rest of a region
converge to a magnetic reading that avoids the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The mean-square distance of the finite forecasts to a reading outside
the region has the expected limit on each lattice row. -/
theorem row_limit (hν : IsFreeBoundaryState betaChi ν) (a : ℕ → Spacing) {D : Set ℂ}
    (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ) (i : ℕ) (b c : Reading)
    (hc : ∀ k ∈ c.s, planePosition (a i) k.1 ∉ D) :
    Tendsto (fun nk : ℕ × ℕ => ∑ w : Law.Words (i,nk), Law.mass (i,nk) w *
      (predicted a D (waves b) (i,nk) w - c.wave (i,nk) w)^2) (atTop.curry atTop)
      (𝓝 (∫ σ, (c.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure)) := by
  let L := ∫ σ, (b.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure
  have hlow {η : ℝ} (hη : 0 < η) : ∀ᶠ nk in atTop.curry atTop, L - η ≤ loss a D b (i,nk) := by
    rcases hD with hD | hD
    · obtain ⟨A,hA⟩ := sites_finite (a i) hD
      exact lower_finite hν a D i b hA hη
    · obtain ⟨C,hC⟩ := sites_finite (a i) hD
      exact lower_cofinite hν a D i b hC hη
  have hloss : Tendsto (fun nk : ℕ × ℕ => loss a D b (i,nk)) (atTop.curry atTop) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · filter_upwards [hlow (half_pos (sub_pos.mpr hx))] with nk h
      linarith only [h,hx]
    · obtain ⟨c',hc',he⟩ := Predict.conditional_reading ν
        (Scaling.Equator.Contact.Outer.Multiply.Magnetic.measurable_value b)
        (fun σ => b.le_one _) (a i) D (sub_pos.mpr hx)
      have hd := distance_add ν (a i) D b c' hc'
      have hlt : ‖b.lattice ν - c'.lattice ν‖^2 < x := by
        rw [hd]
        change L + _ < x
        linarith only [he]
      filter_upwards [(Predict.table_sq_limit hν i b c').eventually_lt_const hlt] with nk h
      refine lt_of_le_of_lt ?_ h
      rw [loss_add a D b c' (i,nk) hc']
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (UniqueCFT.Entropy.weight_nonneg _ _) (sq_nonneg _))
  have h := (Predict.table_sq_limit hν i b c).sub hloss
  rw [distance_add ν (a i) D b c hc,add_sub_cancel_left] at h
  refine h.congr fun nk => ?_
  change (∑ w : Law.Words (i,nk), Law.mass (i,nk) w *
    (b.wave (i,nk) w - c.wave (i,nk) w)^2) - loss a D b (i,nk) = _
  rw [loss_add a D b c (i,nk) hc,add_sub_cancel_left]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem forecast (r : Realization ρ ν.toMeasure μ π G (fun n => Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {D : Set ℂ}
    (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ) (hreg : Regular ρ ν μ π G a D)
    (b : ℕ → Reading) {g : Field 2 → ℝ} (hg : Measurable[zeroRecord] g) (hb : ∀ φ, |g φ| ≤ 1)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - g (G ξ))^2 ∂ρ) U (𝓝 0)) :
    ∃ (c : ℕ → Reading) (g' : Field 2 → ℝ),
      (∀ i, ∀ k ∈ (c i).s, planePosition (a i) k.1 ∉ D) ∧ Measurable[zeroRecord] g' ∧
      (∀ φ, |g' φ| ≤ 1) ∧ g' =ᵐ[μ.toMeasure] μ.toMeasure[g | Footprint.J μ (closure D)ᶜ] ∧
      Tendsto (fun i => ∫ ξ, ((c i).value (π i ξ) - g' (G ξ))^2 ∂ρ) U (𝓝 0) ∧
      Tendsto (fun p : Index => ∑ w : Law.Words p, Law.mass p w *
        (predicted a D (fun p => (b p.1).wave p) p w - (c p.1).wave p w)^2) (mesh U) (𝓝 0) := by
  let E := μ.toMeasure[g | Footprint.J μ (closure D)ᶜ]
  have hi : MemLp g 2 μ.toMeasure :=
    MemLp.of_bound (hg.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb φ))
  have hE : MemLp E 2 μ.toMeasure := hi.condExp one_le_two
  have hEb : ∀ᵐ φ ∂μ.toMeasure, |E φ| ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall hb)
  obtain ⟨w,hw,hEw⟩ := Footprint.Approximation.read_completed (hE.integrable one_le_two) zeroRecord_le
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono (Footprint.J_le_zeroRecord μ _))
  let g' := clip ∘ w
  have hg' : g' =ᵐ[μ.toMeasure] E := by
    filter_upwards [hEw,hEb] with φ h h'
    rw [h] at h' ⊢
    exact clip_eq h'
  choose c hc hce using fun i : ℕ => Predict.conditional_reading ν
    (Scaling.Equator.Contact.Outer.Multiply.Magnetic.measurable_value (b i))
    (fun σ => (b i).le_one _) (a i) D (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  have hsmall : Tendsto (fun i : ℕ => ∫ σ, ((c i).value σ - expected ν (a i) D (b i) σ)^2 ∂ν.toMeasure)
      U (𝓝 0) :=
    (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (hce i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hu
  refine ⟨c,g',hc,measurable_clip.comp hw.measurable,fun _ => clip_bound _,hg',?_,?_⟩
  · have hp := project_along r hν hS ha hl hn hu b hg hb hlim hreg
    have hL (i : ℕ) : MemLp (expected ν (a i) D (b i)) 2 ν.toMeasure :=
      (Predict.reading_mem ν (b i)).condExp one_le_two
    have h := square_triangle (F := fun i ξ => (c i).value (π i ξ))
      (H := fun i ξ => expected ν (a i) D (b i) (π i ξ)) (g := fun _ ξ => E (G ξ))
      (fun i => (Predict.reading_mem ν (c i)).comp_measurePreserving (r.mesh i))
      (fun i => (hL i).comp_measurePreserving (r.mesh i))
      (fun _ => hE.comp_measurePreserving r.field) (l := (U : Filter ℕ)) ?_ hp
    · refine h.congr fun i => integral_congr_ae ?_
      filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp hg'] with ξ hξ
      rw [show g' (G ξ) = E (G ξ) from hξ]
    · refine hsmall.congr fun i => ?_
      have hsq := (((Predict.reading_mem ν (c i)).sub (hL i)).integrable_sq).aestronglyMeasurable
      rw [← (r.mesh i).map_eq] at hsq ⊢
      exact integral_map (r.mesh i).measurable.aemeasurable hsq
  · rw [Metric.tendsto_nhds]
    intro ε hε
    refine (Scaling.Equator.Loop.Time.Light.eventually_mesh).mpr ?_
    filter_upwards [hsmall.eventually_lt_const hε] with i hi
    have h := (row_limit hν a hD i (b i) (c i) (hc i)).eventually_lt_const hi
    refine (eventually_curry_iff.mp h).mono fun n hn => hn.mono fun k hk => ?_
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (UniqueCFT.Entropy.weight_nonneg _ _) (sq_nonneg _))]
    exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
