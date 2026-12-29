module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Limit
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The recursion obtained by removing the low readings at every step
has the original evolution as its state. Its slow solutions are thus
constant as soon as the slow orbits of that evolution are constant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Finset Real
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Two-sided orbits with slow growth are constant. -/
def Still (T : H →L[ℝ] H) (γ : ℝ) : Prop :=
  ∀ y : ℤ → H, (∀ n, y (n+1) = T (y n)) →
    (∃ B : ℝ, ∀ n, ‖y n‖ ≤ B*exp (γ*n.natAbs)) → ∀ n, y n = y 0

theorem Rigid.of_state {T : H →L[ℝ] H} {f : E →L[ℝ] H} {R : H →L[ℝ] E} {X : ℕ → E →L[ℝ] H}
    {M : ℕ → E →L[ℝ] E} {c C γ : ℝ} (hγ : 0 ≤ γ) (hc : γ < c) (hT : Still T γ)
    (hX : ∀ l, ‖X l‖ ≤ C*exp (-(c*l))) (hM : ∀ l, M l = R.comp (X l))
    (hzero : X 0 = T.comp f) (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (M l))) :
    Rigid M γ := by
  intro v hv hfix
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hX 0)) (Real.exp_pos _)
  have hg : Summable fun l : ℕ => exp (-((c-γ)*l)) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-(c-γ))).le (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith only [hc]))
    refine this.congr fun l => ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hterm (n : ℤ) (l : ℕ) : ‖X l (v (n-1-l))‖ ≤
      C*exp (γ*(n.natAbs+1))*exp (-((c-γ)*l)) := by
    have hn : ((n-1-l).natAbs:ℝ) ≤ n.natAbs+1+l := by
      exact_mod_cast (show (n-1-(l:ℤ)).natAbs ≤ n.natAbs+1+l by omega)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hX l) (hv _)
      (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    linarith only [mul_le_mul_of_nonneg_left hn hγ]
  have hs (n : ℤ) : Summable fun l : ℕ => X l (v (n-1-l)) :=
    Summable.of_norm_bounded (hg.mul_left _) (hterm n)
  let y (n : ℤ) := ∑' l : ℕ, X l (v (n-1-l))
  have hread (n : ℤ) : R (y n) = v n := by
    rw [hfix n]
    unfold y
    rw [ContinuousLinearMap.map_tsum _ (hs n)]
    exact tsum_congr fun l => by rw [hM]; rfl
  have horbit (n : ℤ) : y (n+1) = T (y n) := by
    have h₁ : y (n+1) = X 0 (v n)+∑' l : ℕ, X (l+1) (v (n-1-l)) := by
      unfold y
      rw [(hs (n+1)).tsum_eq_zero_add]
      congr 1
      · congr 2
        push_cast
        ring
      · refine tsum_congr fun l => ?_
        congr 2
        push_cast
        ring
    have h₂ : ∑' l : ℕ, X (l+1) (v (n-1-l)) = T (y n-f (v n)) := by
      have hm : Summable fun l : ℕ => f (M l (v (n-1-l))) := by
        refine ((hs n).mapL (f.comp R)).congr fun l => ?_
        rw [hM]
        rfl
      have hf : f (v n) = ∑' l : ℕ, f (M l (v (n-1-l))) := by
        rw [← hread n]
        unfold y
        rw [ContinuousLinearMap.map_tsum _ (hs n),
          ContinuousLinearMap.map_tsum _ ((hs n).mapL R)]
        exact tsum_congr fun l => by rw [hM]; rfl
      rw [hf]
      unfold y
      rw [← (hs n).tsum_sub hm,ContinuousLinearMap.map_tsum _ ((hs n).sub hm)]
      exact tsum_congr fun l => by rw [hstep]; rfl
    rw [h₁,h₂,hzero,map_sub]
    change T (f (v n))+(T (y n)-T (f (v n))) = T (y n)
    abel
  have hstill := hT y horbit ⟨C*exp γ*∑' l : ℕ, exp (-((c-γ)*l)),fun n => by
    refine (tsum_of_norm_bounded (hg.mul_left _).hasSum (hterm n)).trans_eq ?_
    rw [tsum_mul_left,show γ*((n.natAbs:ℝ)+1) = γ*n.natAbs+γ by ring,Real.exp_add]
    ring⟩
  intro n
  rw [← hread n,hstill n,hread 0]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
