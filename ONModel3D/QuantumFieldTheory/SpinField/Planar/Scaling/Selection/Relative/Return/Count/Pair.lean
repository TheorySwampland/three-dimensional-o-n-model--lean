module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Total
import Mathlib.Tactic.FinCases

/-! Pair the fixed-height endpoints by displacement. Only the two
tangential displacement coordinates enter the count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial twoPoint_pos)
open Equator.Arm.Opening.Guard
open Equator.Window.Bridge (miss)
open Stress.Fixed.Construction.Displacement
open scoped ENNReal

variable {J X U V Λ : Finset Site} {o x : Site} {r R m h : ℕ} {z z' : ℤ} {A : ℝ}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

def slice (r : ℕ) (z : ℤ) : Finset Site := (box r).filter (fun x => x 0 = z)

theorem height_card (hX : X ⊆ move o (box r)) (hz : ∀ x ∈ X, x 0 = z) :
    X.card ≤ (2 * r + 1)^2 := by
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hI : I.card = 2 * r + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  rw [← show (I ×ˢ I).card = (2 * r + 1)^2 by rw [card_product, hI, pow_two]]
  refine card_le_card_of_injOn (fun x => ((x - o) 1, (x - o) 2)) ?_ ?_
  · intro x hx
    have hc := (box_mem_iff _ _).mp (Hole.mem_cube.mp (hX hx))
    exact mem_product.mpr ⟨mem_Icc.mpr (hc 1), mem_Icc.mpr (hc 2)⟩
  · intro x hx y hy he
    have h₀ := (hz x hx).trans (hz y hy).symm
    have h₁ : x 1 - o 1 = y 1 - o 1 := congrArg Prod.fst he
    have h₂ : x 2 - o 2 = y 2 - o 2 := congrArg Prod.snd he
    funext i
    fin_cases i
    · exact h₀
    · change x 1 = y 1
      omega
    · change x 2 = y 2
      omega

theorem by_height (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (hu : ∀ x ∈ U, x 0 = z) (hv : ∀ y ∈ V, y 0 = -z') (F : Site → Site → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, F x y) =
      ∑ d ∈ slice (2 * r) (-(z + z')), ∑ x ∈ U.filter (fun x => x + d ∈ V), F x (x + d) := by
  rw [Hole.by_displacement hU hV, slice, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d 0 = -(z + z')
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd]
    have he : (U.filter fun x => x + d ∈ V) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨hxu, hxv⟩ := mem_filter.mp hx
      have hj := hv _ hxv
      rw [Pi.add_apply, hu x hxu] at hj
      exact hd (by omega)
    rw [he, sum_empty]

theorem row (hν : IsFreeBoundaryState betaChi ν) (hz : 0 < z) (hX : ∀ x ∈ X, x 0 = z)
    (b : ↥(box m)) (h0 : (0 : Site) ∈ box m) (hb : z + b.val 0 < 0)
    (hf : ∀ x ∈ X, Hole.Fits Λ o R m x) (he : ∀ x ∈ X, Hole.Exits ν Λ o R x (x + b.val))
    (hh : ∀ u ∈ missing J o R, ∀ v ∈ missing J o R, u - v ∈ box (2 * h))
    (hA : 0 ≤ A) (hbound : mass (-z) (2 * h) ⟨0,h0⟩ b ≤ ENNReal.ofReal A) :
    (∑ x ∈ X, miss ν J x (x + b.val) Λ * twoPoint ν b.val) ≤
      (missing J o R).card * A + X.card * (12 * axial ν R) := by
  have hs : (∑ x ∈ X, (Hole.inner J o R x ⟨0,h0⟩ b).toReal) ≤ (missing J o R).card * A := by
    rw [← ENNReal.toReal_sum fun _ _ => Hole.inner_finite hν _ _]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hA) ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (inner_sum hz hX b h0 hb hh).trans (mul_le_mul_right hbound _)
  refine (sum_le_sum fun x hx => (le_div_iff₀ (twoPoint_pos hν b.val)).mp
    (Hole.miss_le hν (hf x hx) h0 b (he x hx))).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add hs le_rfl

private theorem fits (hr : r ≤ R) (hm : r + R ≤ m) (hx : x ∈ move o (box r))
    (hΛ : move o (box (r + m)) ⊆ Λ) : Hole.Fits Λ o R m x := by
  have hx' := Hole.mem_cube.mp hx
  refine ⟨fun s hs => hΛ (Hole.mem_cube.mpr ?_), fun s hs => ?_, Hole.box_grow hr hx'⟩
  · rw [add_sub_right_comm]
    exact Hole.box_add hx' hs
  · rw [← sub_sub_sub_cancel_right s x o]
    exact Hole.box_grow (by omega : R + r ≤ m) (Hole.box_sub hs hx')

theorem paired (hν : IsFreeBoundaryState betaChi ν) (hz : 0 < z) (hz' : 0 < z')
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (hu : ∀ x ∈ U, x 0 = z) (hv : ∀ y ∈ V, y 0 = -z') (hr : 2 * r ≤ R) (hm : r + R ≤ m)
    (hA : 0 ≤ A) (hbound : ∀ (h0 : (0 : Site) ∈ box m) (b : ↥(box m)),
      b.val 0 = -(z + z') → b.val ∈ box (2 * r) → mass (-z) (2 * h) ⟨0,h0⟩ b ≤ ENNReal.ofReal A) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ J : Finset Site,
      (∀ u ∈ missing J o R, ∀ v ∈ missing J o R, u - v ∈ box (2 * h)) →
      (∑ x ∈ U, ∑ y ∈ V, miss ν J x y Λ * twoPoint ν (y - x)) ≤
        (↑((4 * r + 1)^2 : ℕ) : ℝ) * ((missing J o R).card * A) +
          (U.card * V.card : ℝ) * (12 * axial ν R) := by
  filter_upwards [Hole.exits hν hr hU hV, eventually_ge_atTop (move o (box (r + m)))] with Λ hE hΛ
  intro J hh
  let S := slice (2 * r) (-(z + z'))
  have hcard : (∑ d ∈ S, ((U.filter fun x => x + d ∈ V).card : ℝ)) = (U.card * V.card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using (by_height hU hV hu hv (fun _ _ => (1 : ℝ))).symm
  have hS : S.card ≤ (4 * r + 1)^2 := by
    have hl := height_card (X := S) (o := 0) (r := 2 * r)
      (fun d hd => Hole.mem_cube.mpr (by simpa only [sub_zero] using (mem_filter.mp hd).1))
      (fun _ hd => (mem_filter.mp hd).2)
    rwa [show 2 * (2 * r) + 1 = 4 * r + 1 by omega] at hl
  have h0 : (0 : Site) ∈ box m := by
    rw [box_mem_iff]
    intro i
    rw [Pi.zero_apply]
    omega
  rw [by_height hU hV hu hv]
  simp only [add_sub_cancel_left]
  calc
    _ ≤ ∑ d ∈ S, ((missing J o R).card * A +
        (U.filter fun x => x + d ∈ V).card * (12 * axial ν R)) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hdR, hdz⟩ := mem_filter.mp hd
      let b : ↥(box m) := ⟨d, Hole.box_grow (by omega : 2 * r ≤ m) hdR⟩
      exact row hν hz (fun x hx => hu x (mem_filter.mp hx).1) b h0 (by change z + d 0 < 0; omega)
        (fun x hx => fits (by omega : r ≤ R) hm (hU (mem_filter.mp hx).1) hΛ)
        (fun x hx => hE x (mem_filter.mp hx).1 _ (mem_filter.mp hx).2) hh hA (hbound h0 b hdz hdR)
    _ = S.card * ((missing J o R).card * A) + (U.card * V.card : ℝ) * (12 * axial ν R) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, hcard]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (mul_nonneg (Nat.cast_nonneg _) hA)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
