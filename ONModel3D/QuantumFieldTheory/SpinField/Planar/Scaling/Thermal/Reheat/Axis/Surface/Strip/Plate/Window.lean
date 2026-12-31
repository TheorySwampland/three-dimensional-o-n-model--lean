module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Place

/-! # Place periodic events inside an angled plate -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Placed Event Slanted Window Bounded)
open Light.Slab.Plate.Placed (lift lift_center lift_first lift_second cast_period_mul reduce_eq_of_address_eq)
open Light.Slab.Tilt (Layer)
open UniqueCFT.Entropy
open scoped Classical

namespace Placed

variable (β : Length.Band) {n h R : ℕ} {T m b : ℕ+} {a τ : ℤ}

private theorem angled_lift (E : Event n) (hr : 2 ≤ R) {late : Bool} {v : ℤ}
    (hin : ∀ z ∈ E.probe.region,
      8*(R:ℤ) ≤ (lift E T m a τ late v).pose.atSite z 0 ∧
      (lift E T m a τ late v).pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (x : ZMod m.val → Tilt.Layer n T b) :
    angled β E x = Slanted.observe β (lift E T m a τ late v) T b h τ (Light.Slab.Plate.read x a h) := by
  let F := lift E T m a τ late v
  have hc (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ 1) (z : Sweep.Site) (hz : z ∈ E.probe.region) :
      E.angledColumn x (E.time+j) z = F.column T b h τ (Light.Slab.Plate.read x a h) j z := by
    have hz' := hin z hz
    have h₀ : 0 ≤ F.pose.atSite z 0+j := by dsimp only [F]; omega
    have h₁ : F.pose.atSite z 0+j ≤ h := by dsimp only [F]; omega
    unfold Event.angledColumn Slanted.column Light.Slab.Plate.read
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
      E.angledColumn x E.time z = F.column T b h τ (Light.Slab.Plate.read x a h) 0 z := by
    simpa only [add_zero] using hc 0 le_rfl zero_le_one z hz
  have h₁ := hc 1 zero_le_one le_rfl
  change (if E.rev then read β E.probe (E.angledColumn x (E.time+1)) (E.angledColumn x E.time)
    else read β E.probe (E.angledColumn x E.time) (E.angledColumn x (E.time+1))) =
    (if E.rev then read β E.probe (F.column T b h τ (Light.Slab.Plate.read x a h) 1) (F.column T b h τ (Light.Slab.Plate.read x a h) 0)
    else read β E.probe (F.column T b h τ (Light.Slab.Plate.read x a h) 0) (F.column T b h τ (Light.Slab.Plate.read x a h) 1))
  split
  · exact read_congr β E.probe h₁ (fun z hz => h₀ z (E.probe.sites_subset_region hz))
  · exact read_congr β E.probe h₀ (fun z hz => h₁ z (E.probe.sites_subset_region hz))

/-- Choose the lifted placements simultaneously, preserving each event
reading and the separation of events at the same time. -/
theorem realize {I : Type*} {S : Finset I} {E : I → Event n} (hp : Placed S E T m b a τ h R) (hr : 2 ≤ R) :
    ∃ F : I → Slanted n, Slanted.Fits S F b h R ∧
      ∀ x : ZMod m.val → Tilt.Layer n T b,
        (∏ i ∈ S, angled β (E i) x) = ∏ i ∈ S, Slanted.observe β (F i) T b h τ (Light.Slab.Plate.read x a h) := by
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
    exact angled_lift β (E i) hr (hinside i hi) x

end Placed

variable {β : Length.Band} {n r : ℕ} {T m b : ℕ+} {a M : ℝ} {I : Type*}

theorem Placed.bounded {S : Finset I} {E : I → Event n} {s τ : ℤ} {h R : ℕ}
    (hp : Placed S E T m b s τ h R)
    (hc : Budget β n r T m b a M) (hw : Window T h R r) :
    Bounded (Strip.Tilt.halfMap β n T b) (T.val*(b.val*a)) s h
      (fun x : ZMod m.val → Layer n T b => ∏ i ∈ S, angled β (E i) x) := by
  have hR := hc.reserve.trans hw.margin
  obtain ⟨F,hf,he⟩ := Placed.realize β hp hR
  obtain ⟨p,hp',hpe,hlen⟩ := hw.copies
  exact Bounded.of_read _ he (Slanted.Fits.open_bound β hf T hR hw.room hw.short p hp' hpe hlen τ
    (by have := hc.reserve; omega) hw.margin hc.price hc.second
    (hc.second_le.trans (by omega)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
