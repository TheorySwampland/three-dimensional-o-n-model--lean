module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Characters of an abelian group separate points by a fixed distance on the circle. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

private def rationalCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples 1) (AddSubgroup.zmultiples 1)
    (Rat.castHom ℝ).toAddMonoidHom <| by
      rintro _ ⟨j,rfl⟩
      change (Rat.castHom ℝ).toAddMonoidHom (j • (1 : ℚ)) ∈ AddSubgroup.zmultiples (1 : ℝ)
      rw [map_zsmul]
      change j • ((1 : ℚ) : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ)
      simpa only [Rat.cast_one] using
        AddSubgroup.zsmul_mem_zmultiples (1 : ℝ) j

private theorem rationalCircle_injective : Function.Injective rationalCircle := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro q hq
  have hq' : ((q : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [rationalCircle, QuotientAddGroup.map_mk] at hq
    exact hq
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp hq'
  refine (AddCircle.coe_eq_zero_iff _).mpr ⟨j,?_⟩
  simp only [zsmul_one] at hj ⊢
  exact_mod_cast hj

private theorem exists_pow_far {z : Circle} (hz : z ≠ 1) :
    ∃ k : ℕ, 1 ≤ ‖((z ^ k : Circle) : ℂ) - 1‖ := by
  by_contra! h
  apply hz
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro k _
  apply (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mpr
  refine Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ?_)
  have hb := (abs_lt.mp ((Complex.abs_re_le_norm (((z ^ k : Circle) : ℂ) - 1)).trans_lt (h k))).1
  simp only [Complex.sub_re, Complex.one_re] at hb
  linarith

/-- Every nonidentity element has a circle character whose value is at distance at least one from one. -/
theorem character_far {G : Type*} [CommGroup G] {g : G} (hg : g ≠ 1) :
    ∃ φ : G →* Circle, 1 ≤ ‖(φ g : ℂ) - 1‖ := by
  obtain ⟨f,hf⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := Additive.ofMul g) (show Additive.ofMul g ≠ 0 from hg)
  let χ : G →* Circle :=
    { toFun := fun x => AddCircle.toCircle (rationalCircle (f (Additive.ofMul x)))
      map_one' := by
        change AddCircle.toCircle (rationalCircle (f 0)) = 1
        rw [map_zero, map_zero, AddCircle.toCircle_zero]
      map_mul' := fun x y => by
        change AddCircle.toCircle (rationalCircle (f (Additive.ofMul x + Additive.ofMul y))) = _
        rw [map_add, map_add, AddCircle.toCircle_add] }
  have hinj := (AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero).comp rationalCircle_injective
  have hc : χ g ≠ 1 := by
    intro he
    apply hf
    apply hinj
    change AddCircle.toCircle (rationalCircle (f (Additive.ofMul g))) =
      AddCircle.toCircle (rationalCircle 0)
    change AddCircle.toCircle (rationalCircle (f (Additive.ofMul g))) = 1 at he
    simpa only [map_zero, AddCircle.toCircle_zero] using he
  obtain ⟨k,hk⟩ := exists_pow_far hc
  exact ⟨(powMonoidHom k).comp χ, hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
