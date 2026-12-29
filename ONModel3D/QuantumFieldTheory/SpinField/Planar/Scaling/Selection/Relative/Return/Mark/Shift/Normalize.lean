module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Coefficient
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Abel

/-! Lift the whole real neutral basis at once. Subtracting its
observed motion at every order leaves a vector in the complement,
where the original right inverse suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Shift

open Center Reference.Action Reference.Action.Series MvPowerSeries Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P G : Module.End ℝ E} {U : ι → E} {J : ι → E →ₗ[ℝ] ℝ}
    {R T : Module.End (MvPowerSeries ι ℝ) (Series ι E)}
    {V : ι → Series ι E}

def correction (R : Module.End (MvPowerSeries ι ℝ) (Series ι E)) (J : ι → E →ₗ[ℝ] ℝ)
    (V : ι → Series ι E) (j : ι) : Series ι E :=
  R (V j) - ∑ i, evaluate (J i) (R (V j)) • V i

theorem initial_correction (hr : ∀ u, term 0 (R u) = 0) (j : ι) :
    term 0 (correction R J V j) = 0 := by
  simp only [correction,map_sub,map_sum,term_smul,Finsupp.antidiagonal_zero,sum_singleton,
    evaluate_coeff,hr,map_zero,zero_smul,sum_const_zero,sub_zero]

theorem fixed_point (hr : ∀ u, term 0 (R u) = 0)
    (U : ι → E) (J : ι → E →ₗ[ℝ] ℝ) (G : Module.End ℝ E) :
    ∃ V : ι → Series ι E, ∀ j, V j = embed (U j) + linear G (correction R J V j) := by
  let H := fun (v : ι → Series ι E) j => embed (U j) + linear G (correction R J v j)
  have hs (n) (v w : ι → Series ι E) (h : ∀ i, Same n (v i) (w i)) (j) :
      Same (n+1) (H v j) (H w j) := by
    apply (same_refl _ _).add
    apply Same.linear
    have ht := gain hr (h j)
    apply ht.sub
    intro d hd
    rw [map_sum,map_sum]
    exact sum_congr rfl fun i _ => product (J i) (hr _) ht (h i) d hd
  obtain ⟨V,hV⟩ := solve H hs
  exact ⟨V,fun j => (congrFun hV j).symm⟩

theorem normalized (h : Splits P U J G)
    (hv : ∀ j, V j = embed (U j) + linear G (correction R J V j)) (i j : ι) :
    evaluate (J i) (V j) = if i = j then 1 else 0 := by
  have he : evaluate (J i) (linear G (correction R J V j)) = 0 := by
    ext d
    rw [evaluate_coeff,term_linear,h.complement,map_zero]
  rw [hv j,map_add,he,add_zero,evaluate_embed,h.pin]
  split <;> simp

theorem correct_zero
    (hn : ∀ i j, evaluate (J i) (V j) = if i = j then 1 else 0)
    (i j : ι) : evaluate (J i) (correction R J V j) = 0 := by
  simp [correction,evaluate_smul,hn,mul_ite]

theorem invariant (h : Splits P U J G)
    (hv : ∀ j, V j = embed (U j) + linear G (correction R J V j)) (j : ι) :
    linear P (V j) + R (V j) =
      V j + ∑ i, evaluate (J i) (R (V j)) • V i := by
  let r := correction R J V j
  have hz : Center.modes U (Center.response J r) = 0 := by
    simp only [Center.modes,Center.response,r,correct_zero (normalized h hv),zero_smul,
      sum_const_zero]
  have he : V j - linear P (V j) = r := by
    rw [hv j,map_add,linear_embed,h.fixed,add_sub_add_left_eq_sub]
    exact (h.solve r).trans (by rw [hz,sub_zero])
  have ha : V j + (∑ i, evaluate (J i) (R (V j)) • V i) =
      R (V j) + linear P (V j) := by
    apply sub_eq_sub_iff_add_eq_add.mp
    exact he
  exact (add_comm _ _).trans ha.symm

theorem lift_basis (h : Splits P U J G)
    (ht : ∀ u, term 0 (T u) = P (term 0 u)) :
    ∃ (V : ι → Series ι E) (L : Matrix ι ι (MvPowerSeries ι ℝ)),
      (∀ j, term 0 (V j) = U j) ∧
      (∀ i j, evaluate (J i) (V j) = if i = j then 1 else 0) ∧
      (∀ i j, constantCoeff (L i j) = 0) ∧
      ∀ j, T (V j) = V j + ∑ i, L i j • V i := by
  let R := T - linear P
  have hr (x) : term 0 (R x) = 0 := by
    rw [show R x = T x - linear P x from rfl,map_sub,ht,term_linear,sub_self]
  obtain ⟨V,hv⟩ := fixed_point hr U J G
  refine ⟨V,Matrix.of fun i j => evaluate (J i) (R (V j)),?_,normalized h hv,?_,?_⟩
  · intro j
    rw [hv j,map_add,initial,term_linear,initial_correction hr,map_zero,add_zero]
  · intro i j
    rw [Matrix.of_apply,← coeff_zero_eq_constantCoeff_apply,evaluate_coeff,hr,map_zero]
  · intro j
    refine Eq.trans ?_ (invariant h hv j)
    rw [show R (V j) = T (V j) - linear P (V j) from rfl]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Shift
end
