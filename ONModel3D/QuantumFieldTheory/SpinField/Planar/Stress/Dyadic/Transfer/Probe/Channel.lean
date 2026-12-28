module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Design

/-! Short and long mixed derivatives are compared in physical units.
The observable multiplying each derivative is always sampled on
the original table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Posterior Scaling
open Mesh.Chain (MeanAbs observedTable)
open Mesh.Root (Nets)
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J} {e : J ↪ I ⊕ Fin 2}
    {b : Spacing} {u : Test} {h a B m D R C w E G : ℝ} {n : ℕ}

private theorem Design.physical (ht : Design T ν b u h a B m D R C w E)
    {X Y : Probe.Sample (I ⊕ Fin 2) → ℝ} {k : ℕ} (hk : k ≤ 3)
    (hy : ∀ p, Y p = h ^ k * X p)
    (hp : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => Y p * (Probe.product T p - m))
      (coefficient a B * (D + D) ^ 6 * Real.sqrt (Real.sqrt E))) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => X p * (Probe.product T p - m))
      (channelPrice h a B D E) := by
  have hc : |h⁻¹ ^ k| ≤ h⁻¹ ^ 3 := by
    rw [abs_of_pos (pow_pos (inv_pos.mpr ht.spacing) _)]
    exact pow_le_pow_right₀ ((one_le_inv₀ ht.spacing).mpr ht.small) hk
  refine (hp.mul hc).congr ?_
  intro p
  rw [hy, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.spacing.ne', one_pow,
    one_mul]

private theorem steps_le (hn : n ≤ 3) (d : Fin n → Axis) : Chain.steps d ≤ 3 :=
  (Finset.card_filter_le Finset.univ _).trans (by simpa using hn)

theorem Design.channel_far (ht : Design T ν b u h a B m D R C w E)
    (hn : n ≤ 3) (i : Fin n → I ⊕ Fin 2) (l : Fin n) (hl : T.pos (i l) ∈ Support.active u)
    (hf : ¬Chain.close T w n i) (d : Fin n → Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => Trim.derivative T ν n i d p * (Probe.product T p - m))
      (channelPrice h a B D E) := by
  obtain ⟨k, hk⟩ := ht.distance hn i l hl hf d
  exact ht.physical (steps_le hn d) (Probe.normal_eq ν T h i d)
    ((Probe.far_weighted ht.bounds ht.rate ht.envelope i d k m).mono
      (farPrice_le ht.rate ht.envelope ht.center hk (add_le_add ht.dimension ht.dimension)))

theorem Design.crop_far (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E)
    (hn : n ≤ 3) (i : Fin n → J) (l : Fin n) (hl : i l = U.root)
    (hfar : ¬Chain.close U w n i) (d : Fin n → Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => Trim.derivative U ν n i d (Trim.restrict e p) * (Probe.product T p - m))
      (channelPrice h a B D E) := by
  have hu := hc.bounds ht.bounds
  obtain ⟨k, hk⟩ := hc.outer.distance hu (hc.inside ht.inside) ht.width ht.room hn i l hl hfar d
  have hp := Trim.preserving_restrict ν e
  have hs := hu.mixed_square ht.rate ht.envelope i d
  have hm := dimension_le e
  have h₁ := Cluster.meanCost_pos ht.rate ht.envelope
  have h₂ := Cluster.scaleCost_pos ht.rate ht.envelope
  have h₃ := Grid.dimension_pos J
  have h₄ : Probe.mixedPrice a B J ≤ Probe.mixedPrice a B (I ⊕ Fin 2) := by
    unfold Probe.mixedPrice
    gcongr
  have hf := (hs.comap hp).mono h₄
  have hi := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hf.integrable
  refine ht.physical (Y := fun p => Probe.unitMixed ν U h i d (Trim.restrict e p))
    (steps_le hn d) (fun p => Probe.normal_eq ν U h i d _) ?_
  refine ⟨hi.integrable_mul (ht.bounds.product_two ht.rate ht.envelope m), ?_⟩
  refine le_trans ?_ (farPrice_le ht.rate ht.envelope ht.center hk
    (add_le_add ht.dimension ht.dimension))
  refine Probe.weighted_abs hf (ht.bounds.product_square ht.rate ht.envelope m) ?_
  have he := integral_map hp.aemeasurable
    (f := fun p => |Probe.unitMixed ν U h i d p|) hs.measurable.abs.aestronglyMeasurable
  rw [hp.map_eq] at he
  refine he.symm.trans_le ((Trim.far_derivative (T := Probe.normal U h)
    ht.rate ht.envelope hu.signal hu.velocity i d k).trans ?_)
  unfold Trim.meanPrice
  gcongr

theorem Design.channel_near (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E)
    (hn : n ≤ 3) (i : Fin n → J) (hi : ∀ j, ‖U.pos (i j) - U.pos U.root‖ ≤ w)
    (d : Fin n → Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p =>
      (Trim.derivative T ν n (e ∘ i) d p - Trim.derivative U ν n i d (Trim.restrict e p)) *
        (Probe.product T p - m)) (channelPrice h a B D E) := by
  have hv := ht.variation hc i hi d
  obtain ⟨hf, hh⟩ := Probe.gap_weighted (ht.bounds.reroot _) hc.trim ht.rate ht.envelope i d m
  refine ht.physical (Y := Probe.gap ν h T U e i d) (steps_le hn d) ?_
    ⟨hf, hh.trans (gapPrice_le ht.rate ht.envelope ht.center hv
      (add_le_add ht.dimension ((dimension_le e).trans ht.dimension)))⟩
  intro p
  rw [Probe.gap, Probe.normal_eq, Probe.normal_eq, mul_sub]
  rfl

theorem Design.channel_one (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (i : J) (hi : ‖U.pos i - U.pos U.root‖ ≤ w) (d : Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p =>
      ((observedTable T ν p).one (e i) d -
        (observedTable U ν (Trim.restrict e p)).one i d) * (Probe.product T p - m))
      (channelPrice h a B D E) := by
  have hv := ht.variation hc (fun _ : Fin 1 => i) (fun _ => hi) (fun _ => d)
  have hf := Probe.gapOne_weighted (ht.bounds.reroot _) hc.trim ht.rate ht.envelope i d m
  let k : ℕ := if d.1 = 0 then 1 else 0
  have hk : k ≤ 3 := by unfold k; split <;> decide
  refine ht.physical (Y := Probe.gapOne ν h T U e i d) hk ?_
    (hf.mono (gapPrice_le ht.rate ht.envelope ht.center hv
      (add_le_add ht.dimension ((dimension_le e).trans ht.dimension))))
  have he : Chain.cost h d = h ^ k := by unfold Chain.cost k; split <;> simp
  intro p
  rw [Probe.gapOne, Probe.normal_one, Probe.normal_one, he, mul_sub]
  rfl

theorem Design.channel_gap (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ Support.active u)
    (hn : n ≤ 3) (i : Fin n → J) (l : Fin n) (hl : i l = U.root)
    (d : Fin n → Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p =>
      (Trim.derivative T ν n (e ∘ i) d p - Trim.derivative U ν n i d (Trim.restrict e p)) *
        (Probe.product T p - m)) (2 * channelPrice h a B D E) := by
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
  have hs : T.pos ((e ∘ i) l) ∈ Support.active u := by rw [Function.comp_apply, hl]; exact hj
  rw [two_mul]
  refine ((ht.channel_far hn (e ∘ i) l hs hf d).sub
    (ht.crop_far hc hn i l hl hh d)).congr ?_
  intro p
  rw [sub_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
