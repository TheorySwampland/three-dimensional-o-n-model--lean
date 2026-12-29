module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Gram.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inner products of two-sided products on the conditional root are the
integrals of the products of the two conditional means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Law (root reference)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

private theorem forecast_congr {α : Type} [DecidableEq α] {D A B : Finset α}
    (m : ProbabilityMeasure (α → Bool)) (h : A = B) (hA : A ⊆ D) (hB : B ⊆ D)
    (f : UniqueCFT.Entropy.Pattern D → ℝ) (w : UniqueCFT.Entropy.Pattern D) :
    Hole.Forecast.forecast m hA f (rest A w) = Hole.Forecast.forecast m hB f (rest B w) := by
  subst h
  rfl

/-- On each finite table the two sides integrate through their forecasts. -/
theorem split_predicted (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y) (b c : Reading) (p : Index)
    (hb : ∀ k ∈ b.s, Contact.planePosition (a p.1) k.1 ∉ Y)
    (hc : ∀ k ∈ c.s, Contact.planePosition (a p.1) k.1 ∉ X) :
    ∑ w : Law.Words p, reference a X Y p w * (b.wave p w * c.wave p w) =
      ∑ w : Law.Words p, Law.mass p w * (predicted a (X ∪ Y) (waves b) p w *
        predicted a (X ∪ Y) (waves c) p w) := by
  obtain ⟨f,_,hf⟩ := wave_outside a Y b p hb
  obtain ⟨h,_,hh⟩ := wave_outside a X c p hc
  have hXY := Finset.union_subset (Law.bits_le a X p) (Law.bits_le a Y p)
  have hr := Predict.resample (Scaling.Equator.Plane.data (Scaling.Equator.Plane.sample p.2.1))
    hXY (Law.bits_disjoint a X Y p hd) f h
  have hf' : waves b p = f ∘ rest (Law.bits a Y p) := funext hf
  have hh' : waves c p = h ∘ rest (Law.bits a X p) := funext hh
  simp only [hf,hh]
  refine hr.trans (Finset.sum_congr rfl fun w _ => ?_)
  rw [predicted,predicted,hf',hh',
    forecast_congr _ (Law.bits_union a X Y p).symm hXY (Law.bits_le a (X ∪ Y) p),
    forecast_congr _ (Law.bits_union a X Y p).symm hXY (Law.bits_le a (X ∪ Y) p)]

theorem predicted_le (a : ℕ → Spacing) (D : Set ℂ) (b : Reading) (p : Index) (w) :
    |predicted a D (waves b) p w| ≤ 1 :=
  Hole.Forecast.forecast_le _ (Law.bits_le a D p) (b.abs_wave_le_one p) _

theorem pair_limit {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {X Y : Set ℂ} (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrZ : Regular ρ ν μ π G a (X ∪ Y)) {b c : ℕ → Reading} {f g : Field 2 → ℝ}
    (hb : Reads ρ π G a U Y b f) (hc : Reads ρ π G a U X c g) :
    Tendsto (fun p : Index => ∑ w : Law.Words p, reference a X Y p w *
      ((b p.1).wave p w * (c p.1).wave p w)) (mesh U)
      (𝓝 (∫ φ, (μ.toMeasure[f | Footprint.J μ (closure (X ∪ Y))ᶜ]) φ *
        (μ.toMeasure[g | Footprint.J μ (closure (X ∪ Y))ᶜ]) φ ∂μ.toMeasure)) := by
  obtain ⟨β,f',_,hfm,hfb,hf,hβ,hβ'⟩ := forecast r hν hS ha hl hn hu hZ hrZ b hb.2.1 hb.2.2.1 hb.2.2.2
  obtain ⟨η,g',_,hgm,hgb,hg,hη,hη'⟩ := forecast r hν hS ha hl hn hu hZ hrZ c hc.2.1 hc.2.2.1 hc.2.2.2
  let P (p : Index) (w : Law.Words p) := predicted a (X ∪ Y) (fun p => (b p.1).wave p) p w
  let Q (p : Index) (w : Law.Words p) := predicted a (X ∪ Y) (fun p => (c p.1).wave p) p w
  have hrow : Tendsto (fun p : Index => ∑ w : Law.Words p, Law.mass p w *
      ((β p.1).wave p w * (η p.1).wave p w)) (mesh U) (𝓝 (∫ φ, f' φ * g' φ ∂μ.toMeasure)) := by
    refine mesh_of_rows (L := fun i => ∫ σ, (β i).value σ * (η i).value σ ∂ν.toMeasure)
      (fun i => Predict.table_mul_limit hν i (β i) (η i)) ?_
    have h := integral_mul_limit (fun i => reading_memLp r.mesh β i) (fun i => reading_memLp r.mesh η i)
      (limit_memLp r.field hfm hfb) (limit_memLp r.field hgm hgb) (fun i _ => (η i).le_one _)
      (fun _ => hfb _) hβ hη
    have hG : ∫ ξ, f' (G ξ) * g' (G ξ) ∂ρ = ∫ φ, f' φ * g' φ ∂μ.toMeasure := by
      rw [← r.field.map_eq]
      exact (integral_map r.field.measurable.aemeasurable
        (((hfm.mul hgm).mono Scaling.Selection.Letter.Packet.Field.Plane.zeroRecord_le le_rfl).aestronglyMeasurable)).symm
    rw [← hG]
    refine h.congr fun i => ?_
    rw [← (r.mesh i).map_eq]
    exact (integral_map (r.mesh i).measurable.aemeasurable
      (((Magnetic.measurable_value (β i)).mul (Magnetic.measurable_value (η i))).aestronglyMeasurable)).symm
  have hint : ∫ φ, f' φ * g' φ ∂μ.toMeasure =
      ∫ φ, (μ.toMeasure[f | Footprint.J μ (closure (X ∪ Y))ᶜ]) φ *
        (μ.toMeasure[g | Footprint.J μ (closure (X ∪ Y))ᶜ]) φ ∂μ.toMeasure :=
    integral_congr_ae (hf.mul hg)
  rw [← hint]
  have hsum : Tendsto (fun p : Index => ∑ w : Law.Words p, Law.mass p w * (P p w * Q p w)) (mesh U)
      (𝓝 (∫ φ, f' φ * g' φ ∂μ.toMeasure)) := by
    have hs := hβ'.sqrt.add hη'.sqrt
    simp only [Real.sqrt_zero,add_zero] at hs
    have hdiff : Tendsto (fun p : Index => ∑ w : Law.Words p, Law.mass p w * (P p w * Q p w) -
        ∑ w : Law.Words p, Law.mass p w * ((β p.1).wave p w * (η p.1).wave p w)) (mesh U) (𝓝 0) := by
      refine squeeze_zero_norm (fun p => ?_) hs
      have hm (w : Law.Words p) : 0 ≤ Law.mass p w := UniqueCFT.Entropy.weight_nonneg _ _
      have h₁ : ∑ w : Law.Words p, Law.mass p w = 1 := UniqueCFT.Entropy.sum_weight _ _
      rw [Real.norm_eq_abs,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ w : Law.Words p, (Law.mass p w * |P p w - (β p.1).wave p w| +
            Law.mass p w * |Q p w - (η p.1).wave p w|) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← mul_sub,abs_mul,abs_of_nonneg (hm w),← mul_add]
          exact mul_le_mul_of_nonneg_left (mul_close (predicted_le a _ (c p.1) p w)
            ((β p.1).abs_wave_le_one p w)) (hm w)
        _ = _ := Finset.sum_add_distrib
        _ ≤ _ := add_le_add (sum_abs_le _ _ _ hm h₁) (sum_abs_le _ _ _ hm h₁)
    simpa only [sub_add_cancel,zero_add] using hdiff.add hrow
  refine hsum.congr' ?_
  rw [EventuallyEq,Scaling.Equator.Loop.Time.Light.eventually_mesh]
  filter_upwards [hb.1,hc.1] with i h₁ h₂
  exact .of_forall fun n => .of_forall fun k => (split_predicted a X Y hd (b i) (c i) (i,n,k) h₁ h₂).symm

/-- The vectors obtained from the conditional root by one reading of each side. -/
def pairVector (V : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)
    (b c : ℕ → Reading) : Light.Ultra.Space V Light.Wave.Layer :=
  Magnetic.op V b (Magnetic.op V c (Light.Ultra.vector V (root a X Y hd)))

theorem pairVector_inner {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U) {X Y : Set ℂ} (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrZ : Regular ρ ν μ π G a (X ∪ Y)) {b c b' c' : ℕ → Reading} {f g f' g' : Field 2 → ℝ}
    (hb : Reads ρ π G a U Y b f) (hc : Reads ρ π G a U X c g)
    (hb' : Reads ρ π G a U Y b' f') (hc' : Reads ρ π G a U X c' g') :
    ⟪pairVector V a X Y hd b c,pairVector V a X Y hd b' c'⟫_ℂ =
      ((∫ φ, (μ.toMeasure[fun φ => f φ * f' φ | Footprint.J μ (closure (X ∪ Y))ᶜ]) φ *
        (μ.toMeasure[fun φ => g φ * g' φ | Footprint.J μ (closure (X ∪ Y))ᶜ]) φ ∂μ.toMeasure : ℝ) : ℂ) := by
  have h := (pair_limit r hν hS ha hl hn hu hd hZ hrZ (hb.multiply r.mesh r.field hb')
    (hc.multiply r.mesh r.field hc')).mono_left hv
  simp only [pairVector,Magnetic.op,Light.Ultra.operator_vector]
  refine tendsto_nhds_unique (Light.Ultra.inner_vector V _ _)
    (((Complex.continuous_ofReal.tendsto _).comp h).congr fun p => ?_)
  have hcoord (b c : ℕ → Reading) (w : Law.Words p) :
      ((Light.Ultra.act (Reading.multiplier b) (Light.Ultra.act (Reading.multiplier c)
        (root a X Y hd))).val p).ofLp w =
      (((b p.1).wave p w * ((c p.1).wave p w * √(reference a X Y p w)) : ℝ) : ℂ) := by
    change (Law.row (fun p => (b p.1).wave p) p (Law.row (fun p => (c p.1).wave p) p
      ((root a X Y hd).val p))).ofLp w = _
    rw [Law.row_apply,Law.row_apply,Law.root_apply]
    push_cast
    ring
  rw [PiLp.inner_apply,Function.comp_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [RCLike.inner_apply',hcoord,hcoord,Complex.conj_ofReal,← Complex.ofReal_mul]
  congr 1
  rw [Magnetic.wave_multiply,Magnetic.wave_multiply]
  have hs := Real.mul_self_sqrt (Law.reference_nonneg a X Y p w)
  linear_combination -((b p.1).wave p w * (c p.1).wave p w * (b' p.1).wave p w * (c' p.1).wave p w) * hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
