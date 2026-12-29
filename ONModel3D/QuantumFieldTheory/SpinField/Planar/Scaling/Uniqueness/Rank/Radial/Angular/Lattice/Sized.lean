module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Sized.Panel
import Mathlib.Tactic.Positivity

/-! Reflected pairs cost at most their original price. Joining the
two tables therefore only requires a uniform cross-pair bound. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology
variable {n m : ℕ} {M L K α Δ : ℝ}

variable {z : Config 2 n} {w : Config 2 m} {d : Fin n → ℝ} {e : Fin m → ℝ}

theorem Sized.inverted (h : Sized α M z d) (hz : Good z) (hα : 0 < α) :
    Sized α M (inversion ∘ z) d := by
  refine ⟨h.pos,h.le,fun i j hij => ?_⟩
  have hd := radius_pos (sub_ne_zero.mpr (hz.1.ne hij))
  have hp := mul_pos (radius_pos (hz.2.1 i)) (radius_pos (hz.2.1 j))
  have hl : radius (z i-z j) ≤ radius (inversion (z i)-inversion (z j)) := by
    have ht : radius (inversion (z i)-inversion (z j)) =
        radius (z i-z j) / (radius (z i)*radius (z j)) :=
      UniqueCFT.radius_sub_inversion (hz.2.1 i) (hz.2.1 j)
    rw [ht]
    exact le_div_self hd.le hp
      ((mul_le_of_le_one_left (radius_pos (hz.2.1 j)).le (hz.2.2 i).le).trans (hz.2.2 j).le)
  exact (mul_le_mul_of_nonneg_left (add_le_add_right
    (Real.rpow_le_rpow_of_nonpos hd hl (neg_nonpos.mpr hα.le)) _)
    (mul_pos (h.pos i) (h.pos j)).le).trans (h.pair i j hij)

private theorem gap_swap (x y : Point 2) : gap α x y = gap α y x := by
  rw [gap,gap,← neg_sub (y) (x),radius_neg]

theorem Sized.append (hz : Sized α M z d) (hw : Sized α L w e)
    (hc : ∀ i j, gap α (z i) (w j) ≤ K) :
    Sized α (max M (max L K)) (Fin.append z w) (Fin.append d e) := by
  have hcross (i j) : d i * e j * gap α (z i) (w j) ≤ max M (max L K) := by
    have hn : 0 ≤ gap α (z i) (w j) := add_nonneg zero_le_one
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    exact (mul_le_of_le_one_left hn ((mul_le_of_le_one_left (hw.pos j).le (hz.le i)).trans (hw.le j))).trans
      ((hc i j).trans ((le_max_right L K).trans (le_max_right ..)))
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left a => rw [Fin.append_left]; exact hz.pos a
    | right a => rw [Fin.append_right]; exact hw.pos a
  · intro i
    cases i using Fin.addCases with
    | left a => rw [Fin.append_left]; exact hz.le a
    | right a => rw [Fin.append_right]; exact hw.le a
  · intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact (hz.pair _ _ (mt (congrArg _) hij)).trans (le_max_left ..)
    · exact hcross _ _
    · rw [mul_comm (e _) (d _),gap_swap]
      exact hcross _ _
    · exact (hw.pair _ _ (mt (congrArg _) hij)).trans
        ((le_max_left ..).trans (le_max_right ..))


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem Track.joined (A : Track α X) (B : Track α Y) (hα : 0 < α) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x y, Sized α M (Fin.append (inversion ∘ A.z x) (B.z y))
      (Fin.append (A.d x) (B.d y)) := by
  obtain ⟨M,hm,ha⟩ := A.paid
  obtain ⟨L,_,hb⟩ := B.paid
  obtain ⟨K,hc⟩ := A.cross B
  exact ⟨_,hm.trans (le_max_left M (max L K)),fun x y =>
    ((ha x).inverted (A.good x) hα).append (hb y) (hc x y)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
