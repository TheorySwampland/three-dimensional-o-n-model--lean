module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Design

/-! # Estimate the physical mixed derivatives on retained and discarded tuples -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

private theorem Design.physical (ht : Design T ν b u η h a B m D R w E G)
    {X Y : Probe.Sample I → ℝ} {k : ℕ} (hk : k ≤ 3)
    (hy : ∀ p, Y p = h ^ k * X p)
    (hp : MeanAbs (joint ν I).toMeasure (fun p => Y p * Report.mark T η m p)
      (price a B m ρ D E)) :
    MeanAbs (joint ν I).toMeasure (fun p => X p * Report.mark T η m p)
      (channelPrice h a B m ρ D E) := by
  have hc : |h⁻¹ ^ k| ≤ h⁻¹ ^ 3 := by
    rw [abs_of_pos (pow_pos (inv_pos.mpr ht.spacing) _)]
    exact pow_le_pow_right₀ ((one_le_inv₀ ht.spacing).mpr ht.small) hk
  refine (hp.mul hc).congr ?_
  intro p
  rw [hy, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.spacing.ne', one_pow,
    one_mul]

private theorem steps_le (hn : n ≤ 3) (d : Fin n → Axis) : Chain.steps d ≤ 3 :=
  (Finset.card_filter_le Finset.univ _).trans (by simpa using hn)

theorem Design.channel_far (ht : Design T ν b u η h a B m D R w E G)
    (hn : n ≤ 3) (i : Fin n → I) (l : Fin n) (hl : T.pos (i l) ∈ u)
    (hf : ¬Chain.close T w n i) (d : Fin n → Axis) :
    MeanAbs (joint ν I).toMeasure
      (fun p => Trim.derivative T ν n i d p * Report.mark T η m p)
      (channelPrice h a B m ρ D E) := by
  obtain ⟨k, hk⟩ := ht.distance hn i l hl hf d
  exact ht.physical (steps_le hn d) (Probe.normal_eq ν T h i d)
    ((Report.far ht.bounds ht.rate ht.envelope η m i d k).mono
      (far_le ht.rate ht.envelope m ρ ht.dimension hk))

theorem Design.crop_far (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E)
    (hn : n ≤ 3) (i : Fin n → J) (l : Fin n) (hl : i l = U.root)
    (hfar : ¬Chain.close U w n i) (d : Fin n → Axis) :
    MeanAbs (joint ν I).toMeasure
      (fun p => Trim.derivative U ν n i d (Trim.restrict e p) * Report.mark T η m p)
      (channelPrice h a B m ρ D E) := by
  have hu := hc.bounds ht.bounds
  obtain ⟨k, hk⟩ := hc.outer.distance hu (hc.inside ht.inside) ht.width ht.room hn i l hl hfar d
  have hp := Trim.preserving_restrict ν e
  have hs := hu.mixed_square ht.rate ht.envelope i d
  have hm := dimension_le e
  have h₁ := Cluster.meanCost_pos ht.rate ht.envelope
  have h₂ := Cluster.scaleCost_pos ht.rate ht.envelope
  have h₃ := Grid.dimension_pos J
  have h₄ : Probe.mixedPrice a B J ≤ Probe.mixedPrice a B I := by
    unfold Probe.mixedPrice
    gcongr
  have hf := (hs.comap hp).mono h₄
  refine ht.physical (Y := fun p => Probe.unitMixed ν U h i d (Trim.restrict e p))
    (steps_le hn d) (fun p => Probe.normal_eq ν U h i d _) ?_
  refine (Report.weighted ht.bounds ht.rate ht.envelope η m hf ?_).mono
    (far_le ht.rate ht.envelope m ρ ht.dimension hk)
  have he := integral_map hp.aemeasurable
    (f := fun p => |Probe.unitMixed ν U h i d p|) hs.measurable.abs.aestronglyMeasurable
  rw [hp.map_eq] at he
  refine he.symm.trans_le ((Trim.far_derivative (T := Probe.normal U h)
    ht.rate ht.envelope hu.signal hu.velocity i d k).trans ?_)
  unfold Trim.meanPrice
  gcongr

theorem Design.channel_near (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E)
    (hn : n ≤ 3) (i : Fin n → J) (hi : ∀ j, ‖U.pos (i j) - U.pos U.root‖ ≤ w)
    (d : Fin n → Axis) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (Trim.derivative T ν n (e ∘ i) d p - Trim.derivative U ν n i d (Trim.restrict e p)) *
        Report.mark T η m p) (channelPrice h a B m ρ D E) := by
  have hv := ht.variation hc i hi d
  have hf := Report.trimmed (ht.bounds.reroot _) hc.trim ht.rate ht.envelope η m i d
  refine ht.physical (Y := fun p =>
    unitMixed ν T h (e ∘ i) d p - unitMixed ν U h i d (Trim.restrict e p))
    (steps_le hn d) ?_ (hf.mono (gap_le ht.rate ht.envelope m ρ ht.dimension
      ((dimension_le e).trans ht.dimension) hv))
  intro p
  rw [Probe.normal_eq, Probe.normal_eq, mul_sub]
  rfl

theorem Design.channel_one (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (i : J) (hi : ‖U.pos i - U.pos U.root‖ ≤ w) (d : Axis) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      ((observedTable T ν p).one (e i) d -
        (observedTable U ν (Trim.restrict e p)).one i d) * Report.mark T η m p)
      (channelPrice h a B m ρ D E) := by
  have hv := ht.variation hc (fun _ : Fin 1 => i) (fun _ => hi) (fun _ => d)
  have hf := Report.trimmed_one (ht.bounds.reroot _) hc.trim ht.rate ht.envelope η m i d
  let k : ℕ := if d.1 = 0 then 1 else 0
  have hk : k ≤ 3 := by unfold k; split <;> decide
  refine ht.physical (Y := fun p =>
    Probe.unitOne ν T h (e i) d p - Probe.unitOne ν U h i d (Trim.restrict e p)) hk ?_
    (hf.mono (gap_le ht.rate ht.envelope m ρ ht.dimension
      ((dimension_le e).trans ht.dimension) hv))
  have he : Chain.cost h d = h ^ k := by unfold Chain.cost k; split <;> simp
  intro p
  rw [Probe.normal_one, Probe.normal_one, he, mul_sub]
  rfl

theorem Design.channel_gap (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ u)
    (hn : n ≤ 3) (i : Fin n → J) (l : Fin n) (hl : i l = U.root)
    (d : Fin n → Axis) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (Trim.derivative T ν n (e ∘ i) d p - Trim.derivative U ν n i d (Trim.restrict e p)) *
        Report.mark T η m p) (2 * channelPrice h a B m ρ D E) := by
  by_cases hh : Chain.close U w n i
  · have hx (j) : ‖U.pos (i j) - U.pos U.root‖ ≤ w := by
      rw [← hl]
      exact (Collision.norm_le_radius _).trans (hh j l)
    exact (ht.channel_near hc hn i hx d).mono
      (le_mul_of_one_le_left ht.channel_nonneg one_le_two)
  have hf : ¬Chain.close T w n (e ∘ i) := by
    intro hp
    apply hh
    intro j k
    rw [hc.pos, hc.pos]
    exact hp j k
  have hs : T.pos ((e ∘ i) l) ∈ u := by rw [Function.comp_apply, hl]; exact hj
  rw [two_mul]
  refine ((ht.channel_far hn (e ∘ i) l hs hf d).sub
    (ht.crop_far hc hn i l hl hh d)).congr ?_
  intro p
  rw [sub_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
