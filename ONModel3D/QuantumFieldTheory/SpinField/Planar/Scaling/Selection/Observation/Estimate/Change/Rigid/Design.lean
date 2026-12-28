module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Price

/-! # Crops and separated labels near every active marked-table position -/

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

def localTV (T : Grid.Table I) (U : Grid.Table J) (ν : Grid.Law) (b : Spacing) (h w : ℝ) :=
  Height.Endpoint.tv ν U.signal (Support.inner b (U.pos U.root) w)
    (Support.exterior T b h (U.pos U.root) w)

structure Crop (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I)
    (ν : Grid.Law) (b : Spacing) (h w E : ℝ) : Prop where
  trim : Trim {T with root := e U.root} U e (100 * w)
  near : localTV T U ν b h w ≤ E
  outer : centerTV ν U b h w E

def Fitted (T : Grid.Table I) (ν : Grid.Law) (b : Spacing) (u : Set (Point 2))
    (η : Fin ρ ↪ I × Fin 2) (h w m E G : ℝ) : Prop :=
  ∀ j, T.pos j ∈ u → ∃ (J : Type) (_ : Fintype J) (U : Grid.Table J) (e : J ↪ I),
    j = e U.root ∧ Crop T U e ν b h w E ∧ Report.Weighted ν T U e η m G

structure Design (T : Grid.Table I) (ν : Grid.Law) (b : Spacing) (u : Set (Point 2))
    (η : Fin ρ ↪ I × Fin 2) (h a B m D R w E G : ℝ) : Prop where
  spacing : 0 < h
  small : h ≤ 1
  rate : 0 < a
  envelope : 1 ≤ B
  dimension : Grid.dimension I ≤ D
  radius : 1 ≤ R
  positions : ∀ i, ‖T.pos i‖ ≤ R
  bounds : Probe.Bounds ν h a B T
  inside : Support.Inside T b h
  width : 0 < w
  short : 8 * h ≤ w
  room : ∀ δ, Nets.shellScale δ → 8 * h ≤ δ * w
  outer : ∀ j, T.pos j ∈ u → centerTV ν {T with root := j} b h w E
  fitted : Fitted T ν b u η h w m E G

omit [Fintype I] [Fintype J] in
theorem normal_trim {M : ℝ} (he : Trim T U e M) (h : ℝ) :
    Trim (normal T h) (normal U h) e M := by
  refine ⟨he.root, he.pos, he.signal, ?_, he.covers⟩
  intro i d c
  exact congrArg (Chain.cost h d • ·) (he.velocity i d c)

theorem Crop.inside (hc : Crop T U e ν b h w E) (hs : Support.Inside T b h) :
    Support.Inside U b h := (hs.reroot _).trim hc.trim

theorem Crop.bounds (hc : Crop T U e ν b h w E) (ht : Probe.Bounds ν h a B T) :
    Probe.Bounds ν h a B U := (ht.reroot _).trim hc.trim

theorem Crop.pos (hc : Crop T U e ν b h w E) (j : J) : U.pos j = T.pos (e j) :=
  hc.trim.pos j

/-- Repetitions in the tuple are allowed. The only support condition is
that every entry lies within the short length of the retained root. -/
theorem Design.variation (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (i : Fin n → J)
    (hi : ∀ j, ‖U.pos (i j) - U.pos U.root‖ ≤ w) (d : Fin n → Axis) :
    Trim.variation (Probe.normal T h) (Probe.normal U h) e ν i d ≤ E := by
  have hu := hc.bounds ht.bounds
  have he := normal_trim hc.trim h
  refine le_trans ?_ hc.near
  refine Trim.variation_le_tv ν e (T := Probe.normal {T with root := e U.root} h)
    (U := Probe.normal U h) (fun j => (ht.bounds.signal j).measurable)
    (fun j => (hu.signal j).measurable) (fun j d t => (hu.velocity j d t).measurable)
    he.signal i d ?_ ?_ ?_
  · funext σ k c
    simp only [Cluster.tuple, Posterior.record, he.signal, he.velocity, Function.comp_apply]
  · intro σ τ hs
    funext j
    exact (hc.inside ht.inside).normal.near ht.short (hi j) (d j) hs
  · exact fun _ hx c => (ht.inside.reroot _).excluded hc.trim ht.width ht.short hx c

theorem Design.distance (ht : Design T ν b u η h a B m D R w E G)
    (hn : n ≤ 3) (i : Fin n → I) (l : Fin n) (hl : T.pos (i l) ∈ u)
    (hf : ¬Chain.close T w n i) (d : Fin n → Axis) :
    ∃ k, Trim.distance (Probe.normal T h) ν i d k ≤ E := by
  have ho : centerTV ν {T with root := i l} b h w E := ht.outer _ hl
  exact ho.distance (ht.bounds.reroot _) (ht.inside.reroot _) ht.width ht.room hn i l rfl hf d

theorem Design.size (ht : Design T ν b u η h a B m D R w E G) : 1 ≤ D :=
  (Grid.one_le_dimension _).trans ht.dimension

theorem Design.slots (ht : Design T ν b u η h a B m D R w E G) : 1 ≤ motionSlots R := by
  unfold motionSlots
  linarith only [ht.radius]

theorem Design.channel_nonneg (ht : Design T ν b u η h a B m D R w E G) :
    0 ≤ channelPrice h a B m ρ D E := by
  have hp := ht.spacing
  have hc := price_nonneg a B m ρ D E
  unfold channelPrice
  positivity

theorem Design.axis_nonneg (ht : Design T ν b u η h a B m D R w E G) :
    0 ≤ axisPrice h a B m ρ D R E := by
  have hp := ht.channel_nonneg
  have hs := ht.slots
  unfold axisPrice
  positivity

theorem Design.shift_nonneg (ht : Design T ν b u η h a B m D R w E G) :
    0 ≤ shiftPrice h a B m ρ D R E :=
  mul_nonneg (add_nonneg (zero_le_one.trans ht.size) zero_le_one) ht.axis_nonneg

theorem Design.cost_le (ht : Design T ν b u η h a B m D R w E G)
    {k : ℕ} (hk : k ≤ 3) :
    (6 * motionSlots R) ^ k * (2 * channelPrice h a B m ρ D E) ≤ axisPrice h a B m ρ D R E :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [ht.slots] : 1 ≤ 6 * motionSlots R) hk)
    (mul_nonneg zero_le_two ht.channel_nonneg)


theorem Crop.outside (hc : Crop T U e ν b h w E) (hw : 0 < w)
    {i : I} (hi : i ∉ Set.range e) :
    w < Critical.Interaction.radius (T.pos i - T.pos (e U.root)) := by
  by_contra! h
  exact hi (hc.trim.covers i (h.trans (by linarith)))

theorem Crop.long (hc : Crop T U e ν b h w E) (hw : 0 < w)
    {i : I} (hi : i ∉ Set.range e) (j k : J) (hr : j = U.root ∨ k = U.root) :
    ¬ Chain.close T w 3 ![i,e j,e k] := by
  intro h
  refine not_le.mpr (hc.outside hw hi) ?_
  rcases hr with rfl | rfl
  · exact h 0 1
  · exact h 0 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
