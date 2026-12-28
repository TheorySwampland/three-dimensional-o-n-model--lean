module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Profile.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Scale

/-! At each return, shift the mark before estimating the profile.
The envelope is computed at the main tail in its original unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Decay.Flat (mesh mesh_val mesh_vanishing)
open Reheat (profile observation distance distance_limit distance_top)
open Return (Schedule Family rowUnit)
open FirstZero.Return (Tail)
open scoped Topology

variable {D α B c : ℝ} {s : Schedule D} {E : Set ℕ} {F : Tail → FieldLaw 2} {U : Tail}

open FirstZero.Return (shift_up shift_down)
open FirstZero.Orbit (Cycle)
open IntegerCharge.Growth.Return (Visits)
open IntegerCharge.Growth.Price (envelope)

variable {q : Cycle} {y : ℝ}

theorem History.shift_root (hh : History s E α B) {V : Tail} (he : E ∈ V.val)
    {v : ℕ → ℕ} (hv : V.val = U.val.map v)
    (hs : ∀ᶠ k in (U.val : Filter ℕ), s.b (v k) = s.b k ∧
      (2:ℝ)^(s.u (v k)) = y * 2^(s.u k)) : Root s U α B y := by
  have h : ∀ᶠ i in (V.val : Filter ℕ),
      Charge.Regular (X (s.b i)) (1+α) B (2^(s.u i)) := by
    have hi : ∀ᶠ i in (V.val : Filter ℕ), i ∈ E := he
    filter_upwards [hi, hh.filter_mono V.property] with i hi hh using hh hi
  rw [hv, Ultrafilter.coe_map, eventually_map] at h
  filter_upwards [h,hs] with k hk ht
  rw [integer_distance ht.2, Nat.cast_pow, Nat.cast_two, ← ht.1]
  exact ⟨ht.2, hk⟩

theorem History.inside (hh : History s E α B) (hE : E ⊆ Return.middle)
    (he : Visits E q) : ∀ᶠ r in (q.radial : Filter ℝ), Root s q.main α B r := by
  rw [Cycle.radial, Ultrafilter.coe_map, eventually_map]
  have hm : ∀ᶠ k in (q.main.val : Filter ℕ), k ∈ Return.middle :=
    mem_of_superset he.centre hE
  filter_upwards [he.inward] with d hd
  refine hh.shift_root hd (v := fun k => k-d) (shift_down d q.main) ?_
  filter_upwards [hm,(s.moves d).filter_mono q.main.property] with k hk hs
  obtain ⟨_,_,hb,hu⟩ := hs hk
  exact ⟨hb, by
    rw [Harmonic.Spatial.unit, ← hu, pow_add, mul_comm (2^(s.u (k-d)) : ℝ),
      inv_mul_cancel_left₀ (by positivity)]⟩

theorem History.outside (hh : History s E α B) (hE : E ⊆ Return.middle)
    (he : Visits E q) : ∀ᶠ r in q.far, Root s q.main α B r := by
  rw [Cycle.far, eventually_map]
  have hm : ∀ᶠ k in (q.main.val : Filter ℕ), k ∈ Return.middle :=
    mem_of_superset he.centre hE
  filter_upwards [he.outward] with d hd
  refine hh.shift_root hd (v := fun k => k+d) (shift_up d q.main) ?_
  filter_upwards [hm,(s.moves d).filter_mono q.main.property] with k hk hs
  obtain ⟨hb,hu,_⟩ := hs hk
  exact ⟨hb, by rw [hu,pow_add,mul_comm]⟩

theorem price (hF : Family s F) (hE : E ⊆ Return.middle)
    (hα : 0 < α) (hB : 0 < B) (hh : History s E α B)
    (hc : 0 < c) (hd : Axis s E c) (he : Visits E q) :
    (∀ b > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ r in (q.radial : Filter ℝ),
      envelope (profile (F q.main)) r ≤ K * profile (F q.main) (b*r)) ∧
    (∀ b > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ r in q.far,
      envelope (profile (F q.main)) r ≤ K * profile (F q.main) (b*r)) := by
  have hs := shape hF hα hB hh hc hd he.centre
  constructor
  · intro b hb
    obtain ⟨K, hK, hk⟩ := root_price hF hα hB hb
    exact ⟨K, hK, (q.radial_pos.and (hh.inside hE he)).mono fun _ ht => hk hs ht.1 ht.2⟩
  intro b hb
  obtain ⟨K, hK, hk⟩ := root_price hF hα hB hb
  have hp := (eventually_gt_atTop 0).filter_mono q.far_le
  exact ⟨K, hK, (hp.and (hh.outside hE he)).mono fun _ ht => hk hs ht.1 ht.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
