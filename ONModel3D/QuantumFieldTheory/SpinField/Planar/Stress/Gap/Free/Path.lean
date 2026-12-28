module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Connecting regular points by axis reflections
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}
variable {S : Finset Space}

/-- The plane through the midpoint interchanges the two endpoints
of any segment parallel to one of the coordinate axes. -/
theorem axis_equal (h : ∀ (j : Fin 3) (z u : Space), u ∉ S → reflect j z u ∉ S →
      z j ≤ u j → f u = f (reflect j z u))
    (hx : x ∉ S) (hy : y ∉ S) (he : ∀ j, j ≠ i → x j = y j) : f x = f y := by
  let z := (1/2 : ℝ) • (x+y)
  have hz : z i = 1/2 * (x i+y i) := rfl
  have hu : reflect i z x = y := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [reflect_apply,ite_eq_left rfl,hz]
      ring
    rw [reflect_apply,ite_eq_right hj,he j hj]
  have hv : reflect i z y = x := by rw [← hu,reflect_twice]
  rcases le_total (x i) (y i) with hxy|hxy
  · have he := h i z y hy (hv.symm ▸ hx) (by linarith only [hz,hxy])
    rwa [hv,eq_comm] at he
  have he' := h i z x hx (hu.symm ▸ hy) (by linarith only [hz,hxy])
  rwa [hu] at he'

/-- One unused first coordinate allows two regular endpoints to be
joined by four axis-parallel segments whose vertices are regular. -/
theorem path_equal (h : ∀ (j : Fin 3) (z u : Space), u ∉ S → reflect j z u ∉ S →
      z j ≤ u j → f u = f (reflect j z u))
    (hx : x ∉ S) (hy : y ∉ S) : f x = f y := by
  classical
  obtain ⟨c,hc⟩ := (S.image fun u => u 0).exists_notMem
  have hu (v : Space) (hv : v 0 = c) : v ∉ S :=
    fun hv' => hc (Finset.mem_image.mpr ⟨v,hv',hv⟩)
  let a : Space := WithLp.toLp 2 ![c,x 1,x 2]
  let b : Space := WithLp.toLp 2 ![c,y 1,x 2]
  let d : Space := WithLp.toLp 2 ![c,y 1,y 2]
  have ha := hu a rfl
  have hb := hu b rfl
  have hd := hu d rfl
  calc
    f x = f a := axis_equal (i := 0) h hx ha (by intro j hj; fin_cases j <;> first | rfl | exact (hj rfl).elim)
    _ = f b := axis_equal (i := 1) h ha hb (by intro j hj; fin_cases j <;> first | rfl | exact (hj rfl).elim)
    _ = f d := axis_equal (i := 2) h hb hd (by intro j hj; fin_cases j <;> first | rfl | exact (hj rfl).elim)
    _ = f y := axis_equal (i := 0) h hd hy (by intro j hj; fin_cases j <;> first | rfl | exact (hj rfl).elim)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
