module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Far

/-! A geometric and probabilistic bound on a full marked table. A crop
uses exactly the same signals and velocities on the retained labels,
including the magnetic reports that it keeps. -/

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

structure Design {I : Type} [Fintype I] (T : Grid.Table (I ⊕ Fin 2))
    (ν : Grid.Law) (b : Spacing) (u : Test) (h a B m D R C w E : ℝ) : Prop
    extends Uniform T u h a B m D R C where
  bounds : Probe.Bounds ν h a B T
  inside : Support.Inside T b h
  width : 0 < w
  short : 8 * h ≤ w
  room : ∀ δ, Nets.shellScale δ → 8 * h ≤ δ * w
  outer : Protected T ν b u h w E

structure Crop {I J : Type} [Fintype I] [Fintype J]
    (T : Grid.Table (I ⊕ Fin 2)) (U : Grid.Table J) (e : J ↪ I ⊕ Fin 2)
    (ν : Grid.Law) (b : Spacing) (h w E : ℝ) : Prop where
  trim : Trim {T with root := e U.root} U e (100 * w)
  near : localTV T U ν b h w ≤ E
  outer : centerTV ν U b h w E

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J} {e : J ↪ I ⊕ Fin 2}
    {b : Spacing} {u : Test} {h a B m D R C w E G : ℝ} {n : ℕ}

theorem Crop.inside (hc : Crop T U e ν b h w E) (hs : Support.Inside T b h) :
    Support.Inside U b h := (hs.reroot _).trim hc.trim

theorem Crop.bounds (hc : Crop T U e ν b h w E) (ht : Probe.Bounds ν h a B T) :
    Probe.Bounds ν h a B U := (ht.reroot _).trim hc.trim

theorem Crop.pos (hc : Crop T U e ν b h w E) (j : J) : U.pos j = T.pos (e j) :=
  hc.trim.pos j

theorem Fitted.extract (hf : Fitted T ν b u h w m E G)
    {j : I ⊕ Fin 2} (hj : T.pos j ∈ Support.active u) :
    ∃ (J : Type) (_ : Fintype J) (U : Grid.Table J) (e : J ↪ I ⊕ Fin 2),
      j = e U.root ∧ Crop T U e ν b h w E ∧ Probe.Weighted ν T U e m G := by
  obtain ⟨J, hJ, U, e, he, hl, ho, hv⟩ := hf j hj
  have hr : j = e U.root := he.root
  subst j
  exact ⟨J, hJ, U, e, rfl, ⟨he, hl, ho⟩, hv⟩

/-- Repetitions in the tuple are allowed. The only support condition is
that every entry lies within the short length of the retained root. -/
theorem Design.variation (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (i : Fin n → J)
    (hi : ∀ j, ‖U.pos (i j) - U.pos U.root‖ ≤ w) (d : Fin n → Axis) :
    Trim.variation (Probe.normal T h) (Probe.normal U h) e ν i d ≤ E := by
  have hu := hc.bounds ht.bounds
  have he := Probe.normal_trim hc.trim h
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

theorem centerTV.distance (ho : centerTV ν U b h w E)
    (hb : Probe.Bounds ν h a B U) (hs : Support.Inside U b h)
    (hw : 0 < w) (hd : ∀ δ, Nets.shellScale δ → 8 * h ≤ δ * w)
    (hn : n ≤ 3) (i : Fin n → J) (l : Fin n) (hl : i l = U.root)
    (hf : ¬Chain.close U w n i) (d : Fin n → Axis) :
    ∃ k, Trim.distance (Probe.normal U h) ν i d k ≤ E := by
  obtain ⟨δ, hδ, k, hk⟩ := Support.split_exists hn hw hf l
  have hm : Support.Split (Probe.normal U h) w i l k δ := hk
  have he := hm.distance ν hs.normal (mul_pos (Support.shell_positive hδ) hw) (hd _ hδ)
    (fun j => (hb.signal j).measurable) (fun j d c => (hb.velocity j d c).measurable) d
  rw [hl] at he
  exact ⟨k, he.trans (ho _ hδ)⟩

theorem Design.distance (ht : Design T ν b u h a B m D R C w E)
    (hn : n ≤ 3) (i : Fin n → I ⊕ Fin 2) (l : Fin n) (hl : T.pos (i l) ∈ Support.active u)
    (hf : ¬Chain.close T w n i) (d : Fin n → Axis) :
    ∃ k, Trim.distance (Probe.normal T h) ν i d k ≤ E := by
  have ho : centerTV ν {T with root := i l} b h w E := ht.outer _ hl
  exact ho.distance (ht.bounds.reroot _) (ht.inside.reroot _) ht.width ht.room hn i l rfl hf d

theorem Design.size (ht : Design T ν b u h a B m D R C w E) : 1 ≤ D :=
  (Grid.one_le_dimension _).trans ht.dimension

theorem Design.slots (ht : Design T ν b u h a B m D R C w E) : 1 ≤ motionSlots R := by
  unfold motionSlots
  linarith only [ht.radius]

theorem Design.channel_nonneg (ht : Design T ν b u h a B m D R C w E) :
    0 ≤ channelPrice h a B D E := by
  have hp := ht.spacing
  have hc := coefficient_pos ht.rate ht.envelope
  unfold channelPrice
  positivity

theorem Design.axis_nonneg (ht : Design T ν b u h a B m D R C w E) :
    0 ≤ axisPrice h a B D R E := by
  have hp := ht.channel_nonneg
  have hs := ht.slots
  unfold axisPrice
  positivity

theorem Design.shift_nonneg (ht : Design T ν b u h a B m D R C w E) :
    0 ≤ shiftPrice h a B D R E :=
  mul_nonneg (add_nonneg (zero_le_one.trans ht.size) zero_le_one) ht.axis_nonneg

theorem Design.cost_le (ht : Design T ν b u h a B m D R C w E)
    {k : ℕ} (hk : k ≤ 3) :
    (6 * motionSlots R) ^ k * (2 * channelPrice h a B D E) ≤ axisPrice h a B D R E :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [ht.slots] : 1 ≤ 6 * motionSlots R) hk)
    (mul_nonneg zero_le_two ht.channel_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
