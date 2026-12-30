module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Predict.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
import Mathlib.Tactic.Linarith

/-! The accuracy is fixed before the lattice row. Pythagoras and the
one-sided loss estimate then compare the finite forecast with a
reading supported outside the region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time.Light (Index mesh)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Arm.Collar (square_triangle)
open Recovery.Plane.Arm.Predict (conditional_reading reading_mem)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing} {β : ℕ → Length.Band}

/-- For fixed accuracy the row bounds hold uniformly over all
readings, once the outer mesh is small enough. -/
theorem row_upper (h : Reheat.Realization S β a z μ) (hs : Opening.Buffer.Screens)
    {D : Set ℂ} (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ b c : Reading, (∀ k ∈ c.s, planePosition (a i) k.1 ∉ D) →
      ∀ᶠ nk in atTop.curry atTop,
        (∑ w : Law.Words (i,nk), Law.mass β (i,nk) w *
          (predicted β a D (waves b) (i,nk) w - c.wave (i,nk) w)^2) ≤
        (∫ σ, (c.value σ - expected (XY.freeState (β i)) (a i) D b σ)^2
          ∂(XY.freeState (β i)).toMeasure) + η := by
  filter_upwards [loss_bound h hs hD (half_pos hη)] with i hi b c hc
  have hx := Predict.table_sq_limit β i b c
  rw [distance_add (XY.freeState (β i)) (a i) D b c hc] at hx
  filter_upwards [hx.eventually_lt_const (lt_add_of_pos_right _ (half_pos hη)),hi b]
    with nk hn hl
  dsimp only at hn
  rw [loss_add β a D b c (i,nk) hc] at hn
  linarith only [hn,hl]

theorem forecast (r : Realization ρ β μ π G
    (fun n => Recovery.Strong.Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (hs : Opening.Buffer.Screens)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {D : Set ℂ}
    (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ) (hreg : Opening.Regular ρ β μ π G a D)
    (b : ℕ → Reading) {g : Field 2 → ℝ} (hg : Measurable[zeroRecord] g) (hb : ∀ φ, |g φ| ≤ 1)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - g (G ξ))^2 ∂ρ) U (𝓝 0)) :
    ∃ (c : ℕ → Reading) (g' : Field 2 → ℝ),
      (∀ i, ∀ k ∈ (c i).s, planePosition (a i) k.1 ∉ D) ∧ Measurable[zeroRecord] g' ∧
      (∀ φ, |g' φ| ≤ 1) ∧ g' =ᵐ[μ.toMeasure] μ.toMeasure[g | Recovery.Plane.Footprint.J μ (closure D)ᶜ] ∧
      Tendsto (fun i => ∫ ξ, ((c i).value (π i ξ) - g' (G ξ))^2 ∂ρ) U (𝓝 0) ∧
      Tendsto (fun p : Index => ∑ w : Law.Words p, Law.mass β p w *
        (predicted β a D (fun p => (b p.1).wave p) p w - (c p.1).wave p w)^2) (mesh U) (𝓝 0) := by
  let E := μ.toMeasure[g | Recovery.Plane.Footprint.J μ (closure D)ᶜ]
  have hi : MemLp g 2 μ.toMeasure :=
    MemLp.of_bound (hg.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb φ))
  have hE : MemLp E 2 μ.toMeasure := hi.condExp one_le_two
  have hEb : ∀ᵐ φ ∂μ.toMeasure, |E φ| ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall hb)
  obtain ⟨w,hw,hEw⟩ := Recovery.Plane.Footprint.Approximation.read_completed (hE.integrable one_le_two) zeroRecord_le
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono (Recovery.Plane.Footprint.J_le_zeroRecord μ _))
  let g' := clip ∘ w
  have hg' : g' =ᵐ[μ.toMeasure] E := by
    filter_upwards [hEw,hEb] with φ h h'
    rw [h] at h' ⊢
    exact clip_eq h'
  choose c hc hce using fun i : ℕ => conditional_reading (XY.freeState (β i))
    (Scaling.Equator.Contact.Outer.Multiply.Magnetic.measurable_value (b i))
    (fun σ => (b i).le_one _) (a i) D (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  have hsmall : Tendsto (fun i : ℕ => ∫ σ, ((c i).value σ - expected (XY.freeState (β i)) (a i) D (b i) σ)^2 ∂(XY.freeState (β i)).toMeasure)
      U (𝓝 0) :=
    (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (hce i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hu
  refine ⟨c,g',hc,measurable_clip.comp hw.measurable,fun _ => clip_bound _,hg',?_,?_⟩
  · have hp := project_along r hS h hu b hg hb hlim hreg
    have hL (i : ℕ) : MemLp (expected (XY.freeState (β i)) (a i) D (b i)) 2 (XY.freeState (β i)).toMeasure :=
      (reading_mem (XY.freeState (β i)) (b i)).condExp one_le_two
    have h := square_triangle (F := fun i ξ => (c i).value (π i ξ))
      (H := fun i ξ => expected (XY.freeState (β i)) (a i) D (b i) (π i ξ)) (g := fun _ ξ => E (G ξ))
      (fun i => (reading_mem (XY.freeState (β i)) (c i)).comp_measurePreserving (r.mesh i))
      (fun i => (hL i).comp_measurePreserving (r.mesh i))
      (fun _ => hE.comp_measurePreserving r.field) (l := (U : Filter ℕ)) ?_ hp
    · refine h.congr fun i => integral_congr_ae ?_
      filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp hg'] with ξ hξ
      rw [show g' (G ξ) = E (G ξ) from hξ]
    · refine hsmall.congr fun i => ?_
      have hsq := (((reading_mem (XY.freeState (β i)) (c i)).sub (hL i)).integrable_sq).aestronglyMeasurable
      rw [← (r.mesh i).map_eq] at hsq ⊢
      exact integral_map (r.mesh i).measurable.aemeasurable hsq
  · rw [Metric.tendsto_nhds]
    intro ε hε
    refine (Scaling.Equator.Loop.Time.Light.eventually_mesh).mpr ?_
    filter_upwards [hsmall.eventually_lt_const (half_pos hε),
      (row_upper h hs hD (half_pos hε)).filter_mono hu] with i hi hk
    refine (eventually_curry_iff.mp (hk (b i) (c i) (hc i))).mono fun n hn => hn.mono fun k hnk => ?_
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (UniqueCFT.Entropy.weight_nonneg _ _) (sq_nonneg _))]
    exact hnk.trans_lt ((add_lt_add_left hi _).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
