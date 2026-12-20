module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! At the angle with squared cosine `1/N` the diagonal square terms
cancel by the sphere identity. The mixed term is a nonzero multiple
of the transverse vector, which determines the longitudinal component. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open scoped InnerProductSpace

theorem xy_eq_smul_of_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Y XY : V} {a₂ m : ℝ} (D : V →ₗ[ℝ] ℝ) (hs : XY ∈ Submodule.span ℝ {Y})
    (hXY : D XY = a₂) (hY : D Y = m) (hm : m ≠ 0) :
    XY = (a₂ / m) • Y := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hs
  rw [← hr,map_smul,smul_eq_mul,hY] at hXY
  rw [← hr,(eq_div_iff hm).mpr hXY]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N m a₂ c d : ℝ} {X Y X₂ Y₂ XY : V}

theorem axis_zero_of_ratio (hc : c ≠ 0) (hd : d ≠ 0) (hcd : d^2 = c^2 * (N-1))
    (hm : m ≠ 0) (ha₂ : a₂ ≠ 0) (hY : Y ≠ 0) (ho : ⟪X,Y⟫_ℝ = 0)
    (hs : X₂ + (N-1) • Y₂ = 0) (hXY : XY = (a₂/m) • Y)
    (hl : ¬ LinearIndependent ℝ ![c • X + d • Y,c^2 • X₂ + (2*c*d) • XY + d^2 • Y₂]) :
    X = 0 := by
  have he : c^2 • X₂ + (2*c*d) • XY + d^2 • Y₂ = (2*c*d*(a₂/m)) • Y := by
    calc
      _ = c^2 • (X₂ + (N-1) • Y₂) + (2*c*d) • XY := by
        rw [smul_add,smul_smul,← hcd,add_right_comm]
      _ = _ := by rw [hs,smul_zero,zero_add,hXY,smul_smul]
  rw [he] at hl
  by_contra hx
  apply hl
  have hk : 2*c*d*(a₂/m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hd) (div_ne_zero ha₂ hm)
  refine linearIndependent_fin2.mpr ⟨smul_ne_zero hk hY,fun r hr => ?_⟩
  have hi := congrArg (fun z => ⟪X,z⟫_ℝ) hr
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,inner_add_right,real_inner_smul_right,
    ho,mul_zero,add_zero] at hi
  exact (mul_ne_zero hc ((inner_self_ne_zero (𝕜 := ℝ)).mpr hx)) hi.symm

theorem axis_zero (hN : 1 < N) (hm : m ≠ 0) (ha₂ : a₂ ≠ 0)
    (hY : Y ≠ 0) (ho : ⟪X,Y⟫_ℝ = 0) (hs : X₂ + (N-1) • Y₂ = 0)
    (hXY : XY = (a₂/m) • Y)
    (hl : let c := 1 / Real.sqrt N
          let d := Real.sqrt (1-c^2)
          ¬ LinearIndependent ℝ ![c • X + d • Y,c^2 • X₂ + (2*c*d) • XY + d^2 • Y₂]) :
    X = 0 := by
  let c := 1 / Real.sqrt N
  have hn := zero_lt_one.trans hN
  have hc : 0 < c := one_div_pos.mpr (Real.sqrt_pos.mpr hn)
  have hc₂ : c^2 = 1 / N := by
    unfold c
    rw [div_pow,one_pow,Real.sq_sqrt hn.le]
  have hd : 0 < 1-c^2 := sub_pos.mpr (hc₂.trans_lt ((div_lt_one hn).mpr hN))
  refine axis_zero_of_ratio hc.ne' (Real.sqrt_pos.mpr hd).ne' ?_ hm ha₂ hY ho hs hXY hl
  rw [Real.sq_sqrt hd.le,hc₂]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
