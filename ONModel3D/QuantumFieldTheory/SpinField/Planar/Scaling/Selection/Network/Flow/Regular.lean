module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Update
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! The update equation of a self-adjoint channel is regular. It determines
the period matrix from the coefficients which are read from the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K} {e : W →L[ℝ] H} {q : ℝ}

/-- The update functional of the reference law. -/
def Reads (θ : ℝ) (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K)
    (U₀ : Update W K) : Prop :=
  ∀ y : Seq (Column W K), HasSum (fun n => (θ⁻¹)^n • (Channel.coefficient t f g D n).comp (y n)) (U₀ y)

omit [FiniteDimensional ℝ W] in
/-- The column of powers at the identity. -/
theorem origin_powers [CompleteSpace W] {θ : ℝ} (hs : |θ| * ‖(1 : W →L[ℝ] W)‖ < 1) (k n : ℕ) :
    powers θ (carry k (0 : W →L[ℝ] W)) n = θ^n • (1 : W →L[ℝ] W) := by
  rw [carry_zero,powers_apply hs,one_pow]

section

variable [CompleteSpace W] {U₀ : Update W K} {θ : ℝ} {k : ℕ}

omit [FiniteDimensional ℝ K] [FiniteDimensional ℝ W] in
theorem Channel.read_sum (h : Channel t f g D e q) (hθ : θ ≠ 0)
    (hs : |θ| * ‖(1 : W →L[ℝ] W)‖ < 1) (h₀ : Reads θ t f g D U₀) (c : Column W K) :
    U₀ (spread c (powers θ (carry k 0))) = (Channel.sum t f g D).comp c := by
  refine (h₀ _).unique ?_
  let L : (K →L[ℝ] K) →L[ℝ] Column W K := (ContinuousLinearMap.compL ℝ W K K).flip c
  refine (L.hasSum h.total).congr_fun fun n => ?_
  rw [spread_apply,origin_powers hs,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul,
    smul_smul,← mul_pow,inv_mul_cancel₀ hθ,one_pow,one_smul]
  rfl

omit [FiniteDimensional ℝ K] [FiniteDimensional ℝ W] in
theorem Channel.read_slope (h : Channel t f g D e q) (hθ : θ ≠ 0)
    (hs : |θ| * ‖(1 : W →L[ℝ] W)‖ < 1) (h₀ : Reads θ t f g D U₀) (c : Column W K) (s : W →L[ℝ] W) :
    U₀ (spread c (fderiv ℝ (fun M : W →L[ℝ] W => powers θ (carry k M)) 0 s)) =
      -((k:ℝ) • (Channel.slope t f g D).comp (c.comp s)) := by
  refine (h₀ _).unique ?_
  let L : (K →L[ℝ] K) →L[ℝ] Column W K := (ContinuousLinearMap.compL ℝ W K K).flip (c.comp s)
  have h₃ := ((L.hasSum h.weighted).const_smul (k:ℝ)).neg
  refine h₃.congr_fun fun n => ?_
  rw [spread_apply,powers_carry_deriv hs,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_smul,smul_smul,map_smul,smul_smul,← neg_smul]
  have h₄ : (θ⁻¹)^n * -((k:ℝ) * ((n+1:ℝ) * θ^n)) = -((k:ℝ) * (n+1:ℝ)) := by
    have : (θ⁻¹)^n * θ^n = 1 := by rw [← mul_pow,inv_mul_cancel₀ hθ,one_pow]
    linear_combination (-(k:ℝ) * (n+1:ℝ)) * this
  rw [h₄]
  rfl

omit [FiniteDimensional ℝ K] in
/-- The linearized equation has only the trivial solution. -/
theorem Channel.trivial (h : Channel t f g D e q) (hθ : θ ≠ 0)
    (hs : |θ| * ‖(1 : W →L[ℝ] W)‖ < 1) (h₀ : Reads θ t f g D U₀) (hk : k ≠ 0) {J : K →L[ℝ] W}
    (hJ : J.comp (g.comp e) = 1) (c : Column W K) (s : W →L[ℝ] W)
    (hc : c = U₀ (spread c (powers θ (carry k 0)) +
      spread (g.comp e) (fderiv ℝ (fun M : W →L[ℝ] W => powers θ (carry k M)) 0 s)))
    (hj : J.comp c = 0) : c = 0 ∧ s = 0 := by
  rw [map_add,h.read_sum hθ hs h₀,h.read_slope hθ hs h₀] at hc
  have hs₀ : s = 0 := h.simple (c := c) (k := k) (Nat.cast_ne_zero.mpr hk) (by
    rw [sub_eq_iff_eq_add,add_comm]
    exact hc)
  refine ⟨?_,hs₀⟩
  rw [hs₀,ContinuousLinearMap.comp_zero,ContinuousLinearMap.comp_zero,smul_zero,neg_zero,
    add_zero] at hc
  obtain ⟨r,hr⟩ := h.complete hc.symm
  rw [hr,← ContinuousLinearMap.comp_assoc,hJ] at hj
  have hr₀ : r = 0 := hj
  rw [hr,hr₀,ContinuousLinearMap.comp_zero]

end

/-- The equation which determines the period matrix from a table. At the
reference law the matrix is the identity. The number of periods in one
long step is `k`. -/
theorem Channel.equation (h : Channel t f g D e q) {θ : ℝ} (hθ : θ ≠ 0)
    (hs : |θ| * ‖(1 : W →L[ℝ] W)‖ < 1) {k : ℕ} (hk : k ≠ 0) {J : K →L[ℝ] W}
    (hJ : J.comp (g.comp e) = 1) {o : V} {U : V → Update W K} (hU : AnalyticAt ℝ U o)
    (h₀ : Reads θ t f g D (U o)) :
    ∃ e' : Chart.Equation o W (Update W K × Column W K × (W →L[ℝ] W))
        (Update W K × Column W K × (W →L[ℝ] W)),
      e'.base = (U o,g.comp e,0) ∧
      (∀ x, e'.map x = (x.1,x.2.1 - x.1 (spread x.2.1 (powers θ (carry k x.2.2))),
        J.comp x.2.1)) ∧
      (∀ v, e'.rhs v = (U v,0,1)) ∧ ∀ x, e'.last x = x.2.2 := by
  have hW : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hK : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let I : Update W K →L[ℝ] Update W K := ContinuousLinearMap.id ℝ (Update W K)
  let j : Column W K →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.compL ℝ W K W J
  have hI (x : Update W K) : I x = x := rfl
  have h₁ : I (U o) (spread (g.comp e) (powers θ (carry k 0))) = g.comp e := by
    rw [hI]
    exact (h.read_sum hθ hs h₀ _).trans h.solves
  have h₂ : ∀ (c : Column W K) (s : W →L[ℝ] W),
      c = I (U o) (spread c (powers θ (carry k 0)) +
        spread (g.comp e) (fderiv ℝ (fun M : W →L[ℝ] W => powers θ (carry k M)) 0 s)) →
      j c = 0 → c = 0 ∧ s = 0 := by
    intro c s hc hj
    rw [hI] at hc
    exact h.trivial hθ hs h₀ hk hJ c s hc hj
  have hj : j (g.comp e) = 1 := hJ
  obtain ⟨e',h₃,h₄,h₅,h₆⟩ := update_equation I spread j (powers_carry hs)
    (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) h₁ hj h₂ hU rfl
  refine ⟨e',h₃,fun x => ?_,h₅,h₆⟩
  rw [h₄,update,hI]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
