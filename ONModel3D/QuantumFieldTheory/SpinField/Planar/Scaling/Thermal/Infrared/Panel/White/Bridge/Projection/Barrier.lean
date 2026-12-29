module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Hit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono

/-! The critical crossing estimate controls every weakened coupling in the band.
The annular law itself is the finite graph law at the actual temperature. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection

open NonGaussian NonGaussian.Bridge
open NonGaussian.Bridge.Chain (Z)
open Equator.Window.Bridge.Protection
open Record.Contact (around around_mem)
open Equator.Window.Bridge.Protection.Crossing
open scoped ENNReal

section Pin

open Stress.Fixed.Gap.Arm.Tail
open Stress.Fixed.Construction.WallGate Stress.Fixed.Construction.WallGate.Angle

private theorem free_cross (β : Length.Band) {Λ S T : Finset Site} (hd : Disjoint S T) {C : ℝ}
    (hc : UniformCross Λ S T C) {q : ↥Λ → ℝ} (hq : q ≤ 1) :
    let g := freeGraph (Length.in_band β.property).1.le Λ
    FK.total g.left g.right (g.weaken q) (Colour.Across g (fun x => x.val ∈ S)
        (fun x => x.val ∈ T)) ≤
      2 * C * FK.total g.left g.right (g.weaken q) (fun _ => True) := by
  let g := freeGraph (Length.in_band β.property).1.le Λ
  let A := region Λ S
  let B := region Λ T
  have hAB : Disjoint A B := region_disjoint hd
  have hJ : g.weaken q ≤ (freeGraph Threshold.betaChi_pos.le Λ).coupling :=
    (show g.weaken q ≤ g.weaken 1 from fun e => g.weaken_mono hq e).trans (g.weaken_one.le.trans (fun _ => (Length.in_band β.property).2))
  suffices h : FK.total g.left g.right (g.weaken q) (Colour.Across g (· ∈ A) (· ∈ B)) ≤
      2 * C * FK.total g.left g.right (g.weaken q) (fun _ => True) by
    simpa only [A, B, mem_region] using h
  refine across_le g (g.weaken_nonneg q) hAB ?_
  intro t ht
  refine le_trans (cross_mono _ _ (g.weaken_nonneg q) hJ
    (show 0 ≤ pinField A t from fun _ => ite_nonneg ht.le le_rfl)
    (show 0 ≤ pinField B t from fun _ => ite_nonneg ht.le le_rfl) le_rfl le_rfl ?_) ?_
  · intro i
    by_cases hi : i ∈ A
    · rw [pinField, pinField, ite_eq_right (Finset.disjoint_left.mp hAB hi), mul_zero]
    · rw [pinField, ite_eq_right hi, zero_mul]
  · unfold A B
    rw [pinField_region, pinField_region]
    exact hc t ht


private theorem crossing (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ ∀ (β : Length.Band) (i : ℕ) (Λ : Finset Site) (z : Site) (q : ↥Λ → ℝ),
      0 ≤ q → q ≤ 1 →
      let g := freeGraph (Length.in_band β.property).1.le Λ
      FK.total g.left g.right (g.weaken q)
          (Colour.Across g (fun x => x.val - z ∈ box (10 * 2^i))
            (fun x => x.val - z ∉ box (L * 2^i))) ≤
        (1/4 : ℝ) * FK.total g.left g.right (g.weaken q) (fun _ => True) := by
  obtain ⟨M,hM,hm⟩ := Thin.smallCross ht (1 / 8) (by norm_num)
  let L := M * 10
  have hL : 10 ≤ L := by unfold L; omega
  refine ⟨L,hL,?_⟩
  intro β i Λ z q _ hq
  let s := 10 * 2^i
  let R := L * 2^i
  let S := Λ.filter fun x => x - z ∈ box s
  let T := Λ.filter fun x => x - z ∉ box R
  have hs : 0 < s := by unfold s; positivity
  have hR : s ≤ R := Nat.mul_le_mul_right _ hL
  have hS (x : Site) (hx : x ∈ S) := Critical.mem_box_norm.mp (Finset.mem_filter.mp hx).2
  have hT (x : Site) (hx : x ∈ T) : (R : ℝ) < ‖x - z‖ :=
    lt_of_not_ge fun h => (Finset.mem_filter.mp hx).2 (Critical.mem_box_norm.mpr h)
  have hle : (s : ℝ) ≤ R := Nat.cast_le.mpr hR
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hx hy =>
    (hT x hy).not_ge ((hS x hx).trans hle)
  have hc := hm s R hs (by unfold s R L; rw [Nat.mul_assoc]) z Λ S T hS
    (fun x hx => (hT x hx).le)
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr (hs.trans_le hR)
  have hsmall : Real.sqrt ((s : ℝ) / R) ≤ 1 :=
    (Real.sqrt_le_sqrt ((div_le_one hr).mpr hle)).trans_eq Real.sqrt_one
  have hu : Angle.UniformCross Λ S T (1/8) := fun t h =>
    (hc t h).trans (mul_le_of_le_one_right (by norm_num) hsmall)
  have h := free_cross β hd hu hq
  have h₁ (x : ↥Λ) : x.val ∈ S ↔ x.val - z ∈ box s := by simp [S]
  have h₂ (x : ↥Λ) : x.val ∈ T ↔ x.val - z ∉ box R := by simp [T]
  simpa only [h₁, h₂, show 2 * (1/8 : ℝ) = 1/4 by norm_num] using h


end Pin

open Classical
open Equator.Window.Bridge.Protection.Colour

private theorem safe_tables (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ ∀ (β : Length.Band) (i : ℕ) (Λ : Finset Site) (z : Site) (q : ↥Λ → ℝ),
      0 ≤ q → q ≤ 1 →
      let g := freeGraph (Length.in_band β.property).1.le Λ
      Z g q / 2 ≤ ∑' n, if Safe g (fun x => x.val - z ∈ box (10 * 2^i))
        (fun x => x.val - z ∉ box (L * 2^i)) n then
        Equator.Window.Bridge.Protection.Colour.weight g q n else 0 := by
  obtain ⟨L,hL,hh⟩ := crossing ht
  exact ⟨L,hL,fun β i Λ z q hq hq' => safe_bound _ _ _ hq (hh β i Λ z q hq hq')⟩

open NonGaussian.Bridge.Chain

@[expose] public def Projects (L : ℕ) : Prop :=
  ∀ (β : Length.Band) (i : ℕ) (Λ : Finset Site) (z : Site) (v : ↥Λ → ℝ),
    0 ≤ v → (∀ x : ↥Λ, x.val ∈ around z (L*2^i) → v x = 0) →
    ∀ (k l : Kernel ↥Λ) (c : ℝ≥0∞),
    let g := freeGraph (Length.in_band β.property).1.le Λ
    (∀ q : ↥Λ → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      act k (Z g) q ≤ c * act l (Z g) q) →
    act k (fun r => ENNReal.ofReal (Real.exp (∑ x, v x*r x)) * Z g r) 1 ≤
      4*c * act l (fun r => ENNReal.ofReal (Real.exp (∑ x, v x*r x)) * Z g r) 1


theorem projects (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ Projects L := by
  obtain ⟨L,hL,h⟩ := safe_tables ht
  refine ⟨L,hL,?_⟩
  intro β i Λ z v hv hs k l c g hkl
  let B := fun x : ↥Λ => x.val - z ∈ box (10 * 2^i)
  let S := fun x : ↥Λ => x.val - z ∉ box (L * 2^i)
  have hb := Root.barrier g B S (h β i Λ z)
  refine hb.transfer hv (k := k) (l := l) (c := c) ?_ ?_
  · intro x hx
    exact hs x (around_mem.mpr (Critical.mem_box_norm.mp (not_not.mp hx)))
  intro q hq
  exact hkl q hq.1 hq.2.1 fun x hx => hq.2.2 x (Critical.mem_box_norm.mpr (around_mem.mp hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection
end
