module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.End
import Mathlib.Tactic.Linarith

/-! Uniform information loss when all six faces are moved inwards.
The same distant record is retained throughout the six moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical NonGaussian MeasureTheory StatisticalMechanics Finset Filter
open Stress.Fixed.Construction.Displacement Scaling.Equator.Window
open Report.Layer (cmi)
open Report.White.Predict
open PhaseDiagram.Pressure (box_mem_iff)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {r k m : ℕ} {B : Finset Site} {C : ℝ}

/-- The record consists of the common rectangular interval and
one prefix in each of the two transverse directions. -/
def ThreeStep (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∃ d : Ramp.Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ K : Finset (Site × Site), K.card ≤ 3 →
    Ramp.Step d (Ramp.White.table hν (susceptibility ν r)) c r (K.biUnion Report.Layer.rect)

theorem threeStep (hs : NineStep hν) : ThreeStep hν := by
  obtain ⟨d,hd⟩ := hs
  exact ⟨d,hd.mono fun _ h c K hk => h c K (by omega)⟩

theorem ThreeStep.budget (hs : ThreeStep hν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, Budget.Bound ν (r/8) 3 C := by
  obtain ⟨d,hd⟩ := hs
  let b := Ramp.White.enlarge d
  refine ⟨b.price,b.price_pos,?_⟩
  have ht : Tendsto (fun r : ℕ => r/8) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (8*n)] with r hr
    change n ≤ r/8
    omega
  filter_upwards [ht.eventually hd, ht.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((2*b.H)^(4*b.p)))] with r hr hsize
  intro c K hk P Q hp hq hP hQ
  exact (Ramp.White.enlarge_step (hr c K hk)).bound hν (Ramp.White.point_bound hν (r/8)
    (le_max_right _ _)) hsize hp hq hP hQ

private theorem add_face {U V P : Finset Site} (h : P ⊆ V) (he : U = V \ P) :
    cmi ν ∅ B V - cmi ν ∅ B U = cmi ν U P B := by
  have hu : U ∪ P = V := by rw [he, sdiff_union_of_subset h]
  rw [cmi, cmi, cmi, hu, empty_union, empty_union, empty_union,
    union_comm U B, union_comm V B]
  ring

private theorem region_subset (hk : 1 ≤ k) (hr : 8*k ≤ r) (i : ℕ) :
    Report.Layer.Geometry.region r k i ⊆ box (2*r+k-1) := by
  intro x hx
  rw [box_mem_iff]
  intro j
  have he := (Report.Layer.Geometry.mem x).mp hx j
  unfold Report.Layer.Geometry.lo Report.Layer.Geometry.hi at he
  split_ifs at he <;> omega

theorem cube_increment (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < C)
    (h : Budget.Bound ν (r/8) 3 C) (hk : 1 ≤ k) (hr : 8*k ≤ r) (hm : m*k ≤ r/8)
    (hb : Disjoint B (box (4*r))) :
    (m : ℝ) * (cmi ν ∅ B (box (2*r+k-1)) - cmi ν ∅ B (box (2*r-1))) ≤
      6 * (49^2 * C) := by
  let t := fun i => cmi ν ∅ B (Report.Layer.Geometry.region r k i)
  have hs (i : ℕ) (hi : i < 6) : (m : ℝ) * (t (i+1) - t i) ≤ 49^2 * C := by
    let d := Report.Layer.Geometry.slab hk hr hi
    let N := Report.Layer.Geometry.length r k i
    have he := Report.Layer.Geometry.enlarged hk hr hi
    have hu : d.D (k+N) ⊆ box (2*r+k-1) :=
      he.symm.subset.trans (region_subset hk hr _)
    have hn : 3*r ≤ N := (Report.Layer.Geometry.lengths hk hr).1
    unfold t
    rw [he, add_face (d.mono (Nat.le_add_right k N)) (Report.Layer.Geometry.old hk hr hi),
      Report.Layer.Geometry.old hk hr hi]
    exact Strip.face d hν ha h hn hr hm hu hb
  have he (i : ℕ) (hi : i ≤ 6) :
      (m : ℝ) * (t i - t 0) ≤ (i : ℝ) * (49^2 * C) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), hs i hi]
  have ht := he 6 le_rfl
  unfold t at ht
  rw [Report.Layer.Geometry.start (by omega), Report.Layer.Geometry.finish (by omega),
    Nat.cast_ofNat] at ht
  exact ht

theorem move_increment (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < C)
    (h : Budget.Bound ν (r/8) 3 C) (hk : 1 ≤ k) (hr : 8*k ≤ r) (hm : m*k ≤ r/8)
    {c : Site} (hb : Disjoint B (move c (box (4*r)))) :
    (m : ℝ) * (cmi ν ∅ B (move c (box (2*r+k-1))) - cmi ν ∅ B (move c (box (2*r-1)))) ≤
      6 * (49^2 * C) := by
  have back (U : Finset Site) : move (-c) (move c U) = U := by
    ext x
    simpa only [neg_add_cancel_left,mem_move] using mem_move (Λ := move c U) (-c) (c+x)
  have hb' : Disjoint (move (-c) B) (move (-c) (move c (box (4*r)))) :=
    (Finset.disjoint_map _).mpr hb
  rw [back] at hb'
  rw [← Centered.translated_cmi hν (-c) ∅ B (move c (box (2*r+k-1))),
    ← Centered.translated_cmi hν (-c) ∅ B (move c (box (2*r-1))), back, back,
    show move (-c) ∅ = ∅ from Finset.map_empty _]
  exact cube_increment hν ha h hk hr hm hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
