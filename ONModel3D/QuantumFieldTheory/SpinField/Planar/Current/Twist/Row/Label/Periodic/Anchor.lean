module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Pole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Record

/-! The two-tag measurement on the critical periodic graph has
the same retained axial price, uniformly under arbitrary further
weakening of the radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic

open NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram Decay.Radial
open Jump (tile guide guide_pos)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival (four)
open Qualification (amplitude)

open Filter StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Current.Field.Trail (word)
open Current.Field.Split (table_four)
open Region (place graph)
open NonGaussian.Threshold (betaChi_pos)

theorem eventual_four (v w i : Site) {C : ℝ}
    (hh : fourPoint (XY.freeState betaChi) i i w v ≤ C) (hC : 0 < C) :
    ∀ᶠ L : Side in atTop, ∀ o : Cube L, ∀ q : Cube L → ℝ, q ≤ 1 →
      four (Region.graph L) (place o v) (place o w) (place o i) (place o i) q ≤ 2*C := by
  have ht := hh.trans_lt (by linarith only [hC] : C < 2*C)
  rw [fourPoint_swap, fourPoint_comm_left, ← table_four] at ht
  filter_upwards [Periodic.eventual_word _ _ ht] with L he o q hq
  refine (Sector.residual_mono (Region.graph L) hq _ _).trans ?_
  change four (Region.graph L) (place o v) (place o w) (place o i) (place o i) 1 ≤ _
  rw [Jump.four_formula]
  simpa only [word, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, Pi.one_apply, Real.sqrt_one, one_mul,
    NonGaussian.Bridge.Graph.weaken_one] using he o

variable {ρ C : ℝ}

/-- Simultaneous in the center and in the depleted table after
choosing the two radii. -/
theorem eventual_anchor (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 0 < C) :
    ∃ A > (0:ℝ), ∀ (s i L : ℕ), 128 ≤ L →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) C (2^(i+1)) →
      ∀ᶠ P : Side in atTop, ∀ o : Cube P, ∀ q : Cube P → ℝ, q ≤ 1 →
        Anchor (Region.graph P) q (place o) betaChi A
          (amplitude (XY.freeState betaChi) (2^(i+1))) s (2^(i+1)) L := by

  let β : Band := ⟨betaChi,by exact ⟨half_le_self betaChi_pos.le,le_rfl⟩⟩
  obtain ⟨A,hA,h⟩ := Axis.anchor hρ hρ' hC
  refine ⟨2*A,by positivity,?_⟩
  intro s i L hL hi
  let t := 2^(i+1)
  let b := amplitude (XY.freeState betaChi) t
  have he : ∀ᶠ P : Side in atTop, ∀ z ∈ box (2*s), ∀ v ∈ box (3*s),
      ∀ x ∈ tile t z, ∀ w ∈ tile t z,
      L*t ≤ rad (v-z) → w-x ∉ box (t/2) →
      ∀ o : Cube P, ∀ q : Cube P → ℝ, q ≤ 1 →
      four (Region.graph P) (place o v) (place o w) (place o x) (place o x) q ≤
        2*(A*b*guide betaChi z v) := by
    refine (eventually_all_finset _).mpr fun z _ => (eventually_all_finset _).mpr fun v _ =>
      (eventually_all_finset _).mpr fun x hx => (eventually_all_finset _).mpr fun w _ => ?_
    by_cases hv : L*t ≤ rad (v-z)
    · by_cases hw : w-x ∉ box (t/2)
      · have hp : 0 < b := (Return.Active.band β).amplitude_pos _
        have hg := guide_pos (β := betaChi) ⟨betaChi_pos,le_rfl⟩ z v
        have hb := h β i hi z x w v hx hw ((Nat.mul_le_mul_right _ hL).trans hv)
        exact (eventual_four v w x hb (by change 0 < A*b*guide betaChi z v; positivity)).mono
          fun _ hl _ _ => hl
      exact Eventually.of_forall fun _ _ h' => (hw h').elim
    exact Eventually.of_forall fun _ h' => (hv h').elim
  filter_upwards [he] with P hP o q hq z hz v hv hD x hx w hw hgap
  exact (hP z hz v hv x hx w hw hD hgap o q hq).trans_eq (by dsimp [t,b]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic
