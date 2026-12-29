module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Event.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Record

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site

/-! # Place periodic events inside an angled plate -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open UniqueCFT.Entropy
open scoped Classical

/-- Events lie near one of the two time centers and fit in the open angled
segment after choosing a lift of each periodic placement. -/
structure Placed {n : ℕ} {I : Type*} (S : Finset I) (E : I → Event n)
    (T m b : ℕ+) (a τ : ℤ) (h R : ℕ) : Prop where
  time : ∀ i ∈ S, ∃ late : Bool,
    |(E i).time - (τ + (if late then ((T.val/2:ℕ):ℤ) else 0))| ≤ 2*(R:ℤ)
  inside : ∀ i ∈ S, ∃ v : ℤ, ∀ z ∈ (E i).probe.region,
    let u := (E i).time + (E i).pose.atSite z 0 - a + v*m.val
    8*(R:ℤ) ≤ u ∧ u ≤ (h:ℤ)-8*R
  injective : ∀ i ∈ S, Set.InjOn ((E i).pose.reduce m b) ↑(E i).probe.region
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (E i).time = (E j).time →
    Disjoint ((E i).probe.region.image ((E i).pose.reduce m b))
      ((E j).probe.region.image ((E j).pose.reduce m b))

namespace Placed

variable {n h R : ℕ} {T m b : ℕ+} {a τ : ℤ}

private def lift (E : Event n) (T m : ℕ+) (a τ : ℤ) (late : Bool) (v : ℤ) : Slanted n where
  probe := E.probe
  pose := E.pose.move (Pi.single 0 (E.time-a+v*m.val))
  rev := E.rev
  late := late
  lag := E.time - (τ + (if late then ((T.val/2:ℕ):ℤ) else 0))

private theorem lift_center (E : Event n) (T m : ℕ+) (a τ : ℤ) (late : Bool) (v : ℤ) :
    (lift E T m a τ late v).center T τ = E.time := by
  unfold Slanted.center lift
  exact add_sub_cancel _ _

private theorem lift_first (E : Event n) (T m : ℕ+) (a τ : ℤ) (late : Bool) (v : ℤ) (z : Sweep.Site) :
    (lift E T m a τ late v).pose.atSite z 0 = E.time+E.pose.atSite z 0-a+v*m.val := by
  simp only [lift, Pose.atSite_move, Pi.add_apply, Pi.single_eq_same]
  omega

private theorem lift_second (E : Event n) (T m : ℕ+) (a τ : ℤ) (late : Bool) (v : ℤ) (z : Sweep.Site) :
    (lift E T m a τ late v).pose.atSite z 1 = E.pose.atSite z 1 := by
  simp [lift, Pose.atSite_move]

private theorem cast_period_mul (m : ℕ+) (v : ℤ) : ((v*m.val : ℤ) : ZMod m.val) = 0 := by
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]

private theorem address_lift (E : Event n) (T m b : ℕ+) (a τ : ℤ) (late : Bool) (v : ℤ) (z : Sweep.Site) :
    ((((lift E T m a τ late v).address b z).1 : ZMod m.val), ((lift E T m a τ late v).address b z).2) =
      E.pose.reduce m b z + (((E.time-a:ℤ):ZMod m.val), (0:ZMod b.val)) := by
  rw [Pose.reduce_apply]
  apply Prod.ext
  · change ((lift E T m a τ late v).pose.atSite z 0 : ZMod m.val) =
      (E.pose.atSite z 0 : ZMod m.val) + (E.time-a:ℤ)
    rw [lift_first, Int.cast_add, cast_period_mul, add_zero, Int.cast_sub, Int.cast_add, Int.cast_sub]
    rw [add_comm (E.time : ZMod m.val), add_sub_assoc]
  · change ((lift E T m a τ late v).pose.atSite z 1 : ZMod b.val) = (E.pose.atSite z 1 : ZMod b.val) + 0
    rw [lift_second, add_zero]

private theorem reduce_eq_of_address_eq {E E' : Event n} {late late' : Bool} {v v' : ℤ} {z z' : Sweep.Site}
    (ht : E.time = E'.time)
    (he : (lift E T m a τ late v).address b z = (lift E' T m a τ late' v').address b z') :
    E.pose.reduce m b z = E'.pose.reduce m b z' := by
  have hh := congrArg (fun p : ℤ × ZMod b.val => ((p.1 : ZMod m.val), p.2)) he
  rw [address_lift, address_lift, ht] at hh
  exact add_right_cancel hh

private theorem angled_lift (E : Event n) (hr : 2 ≤ R) {late : Bool} {v : ℤ}
    (hin : ∀ z ∈ E.probe.region,
      8*(R:ℤ) ≤ (lift E T m a τ late v).pose.atSite z 0 ∧
      (lift E T m a τ late v).pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (x : ZMod m.val → Tilt.Layer n T b) :
    E.angled x = (lift E T m a τ late v).observe T b h τ (Plate.read x a h) := by
  let F := lift E T m a τ late v
  have hc (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ 1) (z : Sweep.Site) (hz : z ∈ E.probe.region) :
      E.angledColumn x (E.time+j) z = F.column T b h τ (Plate.read x a h) j z := by
    have hz' := hin z hz
    have h₀ : 0 ≤ F.pose.atSite z 0+j := by dsimp only [F]; omega
    have h₁ : F.pose.atSite z 0+j ≤ h := by dsimp only [F]; omega
    unfold Event.angledColumn Slanted.column Plate.read
    rw [← Int.cast_natCast (Angular.cellIndex h (F.pose.atSite z 0+j)).val,
      Slanted.cell_cast h₀ h₁, ← Int.cast_add]
    change x _ (Tilt.rowShift T (-(E.time+j))) (Tilt.rowShift b (E.pose.atSite z 1)) =
      x _ (Tilt.rowShift T (-(F.center T τ+j))) (Tilt.rowShift b (F.pose.atSite z 1))
    rw [lift_center, lift_second]
    apply congrArg (fun t : ZMod m.val => x t _ _)
    have he : a+(F.pose.atSite z 0+j) = (E.time+j+E.pose.atSite z 0)+v*m.val := by
      dsimp only [F]
      rw [lift_first]
      omega
    rw [he]
    simp only [Int.cast_add, cast_period_mul, add_zero]
  have h₀ (z : Sweep.Site) (hz : z ∈ E.probe.region) :
      E.angledColumn x E.time z = F.column T b h τ (Plate.read x a h) 0 z := by
    simpa only [add_zero] using hc 0 le_rfl zero_le_one z hz
  have h₁ := hc 1 zero_le_one le_rfl
  change (if E.rev then E.probe.read (E.angledColumn x (E.time+1)) (E.angledColumn x E.time)
    else E.probe.read (E.angledColumn x E.time) (E.angledColumn x (E.time+1))) =
    (if E.rev then E.probe.read (F.column T b h τ (Plate.read x a h) 1) (F.column T b h τ (Plate.read x a h) 0)
    else E.probe.read (F.column T b h τ (Plate.read x a h) 0) (F.column T b h τ (Plate.read x a h) 1))
  split
  · exact E.probe.read_congr h₁ (fun z hz => h₀ z (E.probe.sites_subset_region hz))
  · exact E.probe.read_congr h₀ (fun z hz => h₁ z (E.probe.sites_subset_region hz))

/-- Choose the lifted placements simultaneously, preserving each event
reading and the separation of events at the same time. -/
theorem realize {I : Type*} {S : Finset I} {E : I → Event n} (hp : Placed S E T m b a τ h R) (hr : 2 ≤ R) :
    ∃ F : I → Slanted n, Slanted.Fits S F b h R ∧
      ∀ x : ZMod m.val → Tilt.Layer n T b,
        (∏ i ∈ S, (E i).angled x) = ∏ i ∈ S, (F i).observe T b h τ (Plate.read x a h) := by
  choose late hlate using hp.time
  choose v hv using hp.inside
  let F (i : I) := if hi : i ∈ S then lift (E i) T m a τ (late i hi) (v i hi)
    else lift (E i) T m a τ false 0
  have hF (i : I) (hi : i ∈ S) : F i = lift (E i) T m a τ (late i hi) (v i hi) := dite_eq_left hi
  have hinside (i : I) (hi : i ∈ S) (z : Sweep.Site) (hz : z ∈ (E i).probe.region) :
      8*(R:ℤ) ≤ (lift (E i) T m a τ (late i hi) (v i hi)).pose.atSite z 0 ∧
      (lift (E i) T m a τ (late i hi) (v i hi)).pose.atSite z 0 ≤ (h:ℤ)-8*R := by
    rw [lift_first]
    exact hv i hi z hz
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [hF i hi]
    exact hlate i hi
  · intro i hi
    rw [hF i hi]
    exact hinside i hi
  · intro i hi
    rw [hF i hi]
    intro z hz z' hz' he
    exact hp.injective i hi hz hz' (reduce_eq_of_address_eq rfl he)
  · intro i hi j hj hij hlate' hlag
    rw [hF i hi] at hlate' hlag ⊢
    rw [hF j hj] at hlate' hlag ⊢
    have ht : (E i).time = (E j).time := by
      change late i hi = late j hj at hlate'
      change (E i).time-(τ+(if late i hi then ((T.val/2:ℕ):ℤ) else 0)) =
        (E j).time-(τ+(if late j hj then ((T.val/2:ℕ):ℤ) else 0)) at hlag
      rw [hlate'] at hlag
      omega
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨z', hz', he⟩ := Finset.mem_image.mp hp₂
    exact Finset.disjoint_left.mp (hp.apart i hi j hj hij ht)
      (Finset.mem_image_of_mem _ hz) (Finset.mem_image.mpr ⟨z', hz', reduce_eq_of_address_eq ht.symm he⟩)
  · intro x
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hF i hi]
    exact angled_lift (E i) hr (hinside i hi) x

end Placed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
