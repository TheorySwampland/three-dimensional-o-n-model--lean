module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Normalize
import Mathlib.Tactic.Positivity

/-! Control the response and the field variation at every interpolation node. Sum the resulting translation errors with the same weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward

open Filter Finset Reference MeasureTheory
open Recovery.Letter (Word)
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zero_decays sharpen_decays
  zeroMean_sum zeroMean_decays Slim lp_smul)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE ApproxShifts flow)
open Update (Layers)
open scoped Classical

variable {A I T : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter I} {p q : I → Letters A} {a : I → ℝ} {d k n : ℕ}
    {F G H U V : I → Layers A} {D e b : ℝ}
    {hp : ∀ i S x, 0 < entries (p i) S x} {hh : ∀ i, Homogeneous (p i)}
    {X Y : ∀ i, Hilbert (p i)} {S : Finset T}

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Actual.Update.Ring (Step Physical input input_pos)
open Actual.Update.Clip (order)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open NonGaussian

local notation "Ω" => SpinConfiguration 2
variable [Nonempty A] {ν : ProbabilityMeasure Ω} {η : ℝ}
    {m M : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ i S x, 0 < entries (q i) S x}
    (hstep : ∀ᶠ i in l, Step ν hc (p i) (q i) η)
    (hr : Physical ν η) (hs : Potential.Screen ν η)
open Potential.Variation (gap need)

def strength (d k : ℕ) := max (order d k)
  ((range d).sup (fun j => Potential.Variation.need j k))

theorem strength_high (d k : ℕ) : k ≤ strength d k :=
  (le_max_left ..).trans (le_max_left ..)

theorem strength_order (d k : ℕ) : order d k ≤ strength d k :=
  le_max_left ..

theorem strength_input (k : ℕ) {j : ℕ} (hj : j ∈ range (d+1)) :
    input j k ≤ strength d k :=
  (le_sup (f := fun j => input j k) hj).trans
    ((le_max_right ..).trans (strength_order d k))

theorem strength_need (k : ℕ) {j : ℕ} (hj : j ∈ range d) :
    Potential.Variation.need j k ≤ strength d k :=
  (le_sup (f := fun j => Potential.Variation.need j k) hj).trans (le_max_right ..)

include hstep hr in
theorem Light.raw (hk : 0 < k) (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (h : Light l p (input d k) H) :
    Light l q k (fun i => Update.Field.raw hc (hp i) d (H i)) := by
  obtain ⟨e,he,D,hD,h⟩ := h
  obtain ⟨c,hc',C,hC,ht⟩ := Update.Field.result hr m d k hk he hD
  refine ⟨c,hc',C,hC,?_⟩
  filter_upwards [h,hstep] with i hi hu
  exact ht hc _ (hq i) hu hi

include hstep hr in
theorem Light.stage (hk : 0 < k) (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (h : Light l p (strength d k) H) :
    Light l q k (fun i => Overlap.stage hc (hp i) (q i) d (H i)) := by
  refine Light.sum (S := range d) (G := fun j i =>
    Update.Field.source hc (hp i) (q i) (j+1) (H i)) hk ?_
  intro j hj
  exact (Light.raw hstep hr hk hp hq
    (h.lower (strength_input _ (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)))))).center hk

include hstep hs in
theorem Light.column (hk : 2 ≤ k)
    (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (h : Light l p (strength d k) H) (hv : Light l p (strength d k) V) :
    Light l q k (fun i => Column.finite hc (hp i) (d+1) (H i) (V i)) := by
  obtain ⟨e,he,D,hD,h⟩ := h
  obtain ⟨f,hf,E,hE,hv⟩ := hv
  have hl (j : ℕ) (hj : j ∈ range (d+1)) :
      Light l q k (fun i => Potential.increment hc (hp i) j (H i) (V i)) := by
    obtain ⟨b,hb,B,hB,hu⟩ := Potential.tail hs m j k (by omega)
      (lt_min he hf) (add_pos hD hE)
    refine ⟨b,hb,B,hB,?_⟩
    filter_upwards [h,hv,hstep] with i h₁ h₂ h₃
    exact hu hc _ (hq i) h₃
      (h₁.mono (strength_input k hj) (min_le_left ..) (le_add_of_nonneg_right hE.le))
      (h₂.mono (strength_input k hj) (min_le_right ..) (le_add_of_nonneg_left hD.le))
  exact Light.sum (S := range (d+1)) (G := fun j i =>
    Potential.increment hc (hp i) j (H i) (V i)) (by omega) hl

include hstep hs in
theorem Light.line (hk : 2 ≤ k)
    (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (h : Light l p (strength d k) H) (hv : Light l p (strength d k) V) :
    Light l q k (fun i => Line.integral hc (hp i) d (H i) (V i)) := by
  refine Light.sum (S := range (d+1)) (G := fun j i => Line.node d j •
    Column.finite hc (hp i) (d+1) (H i+(j:ℝ) • V i) (V i)) (by omega) ?_
  intro j _
  exact (Light.column hstep hs hk hp hq
    (h.add (hv.scale (j:ℝ)) (by have := strength_high d k; omega)) hv).scale _

include hstep hr hs in
theorem direction (hy : PositiveScale l a)
    (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (hh : ∀ i, Homogeneous (q i)) (hk : 1 ≤ k) (n : ℕ)
    (h : Light l p (need d (2*k)) H) (hv : Light l p (need d (2*k)) V) :
    Light l q 2 (fun i => gap hc (hp i) (q i) d (H i) (V i)) ∧
    Shift l a hh hq (2*k) n (fun i => summed (q i) (gap hc (hp i) (q i) d (H i) (V i))) := by
  obtain ⟨e,he,D,hD,h⟩ := h
  obtain ⟨f,hf,E,hE,hv⟩ := hv
  obtain ⟨c,hc',C,hC,ht⟩ := Potential.Variation.estimate hr hs m d (2*k) (by omega)
    (lt_min he hf) (add_pos hD hE)
  obtain ⟨ρ,hρ,hρ'⟩ := Potential.Variation.result hy hν hη hr m d k hk
    (lt_min he hf) (add_pos hD hE)
  obtain ⟨u,hu⟩ := hρ' n
  constructor
  · refine ⟨c,hc',C+C,add_pos hC hC,?_⟩
    filter_upwards [h,hv,hstep] with i hi hv hs'
    have ho : input (d+1) (2*k) ≤ need d (2*k) := le_max_left ..
    have hp' := ht hc (hp i) (hq i) hs'
      (hi.mono ho (min_le_left ..) (le_add_of_nonneg_right hE.le))
      (hv.mono ho (min_le_right ..) (le_add_of_nonneg_left hD.le))
    rw [Potential.Variation.centered]
    exact zeroMean_decays two_pos (hp'.mono (by omega) le_rfl le_rfl)
  refine Shift.make (u := u) hρ ?_
  filter_upwards [h,hv,hstep,hu] with i hi hv hs' hu
  exact hu hc (hp i) (hq i) (hh i) hs'
    (hi.mono le_rfl (min_le_left ..) (le_add_of_nonneg_right hE.le))
    (hv.mono le_rfl (min_le_right ..) (le_add_of_nonneg_left hD.le))

omit [Nonempty A] in
theorem Light.shifted {G : T → I → Layers A}
    (hf : ∀ j ∈ S, Light l p 2 (G j))
    (h : ∀ j ∈ S, Shift l a hh hp k n (fun i => summed (p i) (G j i)))
    (hy : PositiveScale l a) (hk : 1 ≤ k) :
    Shift l a hh hp k n (fun i => summed (p i) (∑ j ∈ S, G j i)) := by
  simpa only [one_smul] using combine (L := fun _ => 1) hf h hy hk

include hstep hr hs in
set_option maxHeartbeats 900000 in
theorem defect (hy : PositiveScale l a)
    (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (hh : ∀ i, Homogeneous (q i)) (hk : 1 ≤ k) (n : ℕ)
    (h : Light l p (strength d (2*k)) H) (hv : Light l p (strength d (2*k)) V) :
    Light l q 2 (fun i => Line.defect hc (hp i) (q i) d (H i) (V i)) ∧
    Shift l a hh hq (2*k) n (fun i =>
      summed (q i) (Line.defect hc (hp i) (q i) d (H i) (V i))) := by
  let G (j t : ℕ) (i : I) := gap hc (hp i) (q i) j (H i + (t:ℝ) • V i) (V i)
  let U (j : ℕ) (i : I) := Line.weighted d (fun t => G j t i)
  have ht (j) (hj : j ∈ range d) (t : ℕ) := direction hstep hr hs hy hν hη hp hq hh hk n
    ((h.add (hv.scale (t:ℝ)) (by have := strength_high d (2*k); omega)).lower
      (strength_need (2*k) hj)) (hv.lower (strength_need (2*k) hj))
  have hf (j) (hj : j ∈ range d) : Light l q 2 (U j) :=
    Light.sum (S := range (d+1)) (G := fun t i => Line.node d t • G j t i)
      (by decide) fun t _ => (ht j hj t).1.scale _
  have hg (j) (hj : j ∈ range d) :
      Shift l a hh hq (2*k) n (fun i => summed (q i) (U j i)) :=
    combine (S := range (d+1)) (L := Line.node d) (G := G j)
      (fun t _ => (ht j hj t).1) (fun t _ => (ht j hj t).2) hy (by omega)
  exact ⟨Light.sum (G := U) (by decide) hf,Light.shifted hf hg hy (by omega)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end
