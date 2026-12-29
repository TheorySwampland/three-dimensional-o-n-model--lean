module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Edge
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

/-- The state which carries a solution of the reduced recursion. The
solution may be known only up to some level. -/
private theorem state {T : H →L[ℝ] H} {f : E →L[ℝ] H} {R : H →L[ℝ] E} {X : ℕ → E →L[ℝ] H}
    {M : ℕ → E →L[ℝ] E} {c C γ : ℝ} (hγ : 0 ≤ γ) (hc : γ < c)
    (hX : ∀ l, ‖X l‖ ≤ C*exp (-(c*l))) (hM : ∀ l, M l = R.comp (X l))
    (hzero : X 0 = T.comp f) (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (M l)))
    {P : ℤ → Prop} (hP : ∀ i n, i ≤ n → P n → P i) {v : ℤ → E}
    (hv : ∀ n, P n → ‖v n‖ ≤ exp (γ*n.natAbs))
    (hfix : ∀ n, P n → v n = ∑' l : ℕ, M l (v (n-1-l))) :
    ∃ (y : ℤ → H) (B : ℝ), ∀ n, P n → y (n+1) = T (y n) ∧ ‖y n‖ ≤ B*exp (γ*n.natAbs) ∧
      R (y n) = v n ∧ Summable (fun l : ℕ => X l (v (n-1-l))) ∧ y n = ∑' l : ℕ, X l (v (n-1-l)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hX 0)) (Real.exp_pos _)
  have hg : Summable fun l : ℕ => exp (-((c-γ)*l)) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-(c-γ))).le (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith only [hc]))
    refine this.congr fun l => ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hterm (n : ℤ) (hn : P (n-1)) (l : ℕ) : ‖X l (v (n-1-l))‖ ≤
      C*exp (γ*(n.natAbs+1))*exp (-((c-γ)*l)) := by
    have hl : ((n-1-l).natAbs:ℝ) ≤ n.natAbs+1+l := by
      exact_mod_cast (show (n-1-(l:ℤ)).natAbs ≤ n.natAbs+1+l by omega)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hX l)
      (hv _ (hP _ _ (by omega) hn)) (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    linarith only [mul_le_mul_of_nonneg_left hl hγ]
  have hs (n : ℤ) (hn : P (n-1)) : Summable fun l : ℕ => X l (v (n-1-l)) :=
    Summable.of_norm_bounded (hg.mul_left _) (hterm n hn)
  let y (n : ℤ) := ∑' l : ℕ, X l (v (n-1-l))
  have hlow (n : ℤ) (hn : P n) : P (n-1) := hP _ _ (by omega) hn
  have hread (n : ℤ) (hn : P n) : R (y n) = v n := by
    rw [hfix n hn]
    unfold y
    rw [ContinuousLinearMap.map_tsum _ (hs n (hlow n hn))]
    exact tsum_congr fun l => by rw [hM]; rfl
  have horbit (n : ℤ) (hn : P n) : y (n+1) = T (y n) := by
    have hs' := hs n (hlow n hn)
    have h₁ : y (n+1) = X 0 (v n)+∑' l : ℕ, X (l+1) (v (n-1-l)) := by
      unfold y
      rw [(hs (n+1) (by rwa [add_sub_cancel_right])).tsum_eq_zero_add]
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
        refine (hs'.mapL (f.comp R)).congr fun l => ?_
        rw [hM]
        rfl
      have hf : f (v n) = ∑' l : ℕ, f (M l (v (n-1-l))) := by
        rw [← hread n hn]
        unfold y
        rw [ContinuousLinearMap.map_tsum _ hs',ContinuousLinearMap.map_tsum _ (hs'.mapL R)]
        exact tsum_congr fun l => by rw [hM]; rfl
      rw [hf]
      unfold y
      rw [← hs'.tsum_sub hm,ContinuousLinearMap.map_tsum _ (hs'.sub hm)]
      exact tsum_congr fun l => by rw [hstep]; rfl
    rw [h₁,h₂,hzero,map_sub]
    change T (f (v n))+(T (y n)-T (f (v n))) = T (y n)
    abel
  refine ⟨y,C*exp γ*∑' l : ℕ, exp (-((c-γ)*l)),fun n hn => ⟨horbit n hn,?_,hread n hn,
    hs n (hlow n hn),rfl⟩⟩
  refine (tsum_of_norm_bounded (hg.mul_left _).hasSum (hterm n (hlow n hn))).trans_eq ?_
  rw [tsum_mul_left,show γ*((n.natAbs:ℝ)+1) = γ*n.natAbs+γ by ring,Real.exp_add]
  ring

theorem Rigid.of_state {T : H →L[ℝ] H} {f : E →L[ℝ] H} {R : H →L[ℝ] E} {X : ℕ → E →L[ℝ] H}
    {M : ℕ → E →L[ℝ] E} {c C γ : ℝ} (hγ : 0 ≤ γ) (hc : γ < c) (hT : Still T γ)
    (hX : ∀ l, ‖X l‖ ≤ C*exp (-(c*l))) (hM : ∀ l, M l = R.comp (X l))
    (hzero : X 0 = T.comp f) (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (M l))) :
    Rigid M γ := by
  intro v hv hfix
  obtain ⟨y,B,hy⟩ := state hγ hc hX hM hzero hstep (P := fun _ => True) (fun _ _ _ _ => trivial)
    (fun n _ => hv n) (fun n _ => hfix n)
  have hstill := hT y (fun n => (hy n trivial).1) ⟨B,fun n => (hy n trivial).2.1⟩
  intro n
  rw [← (hy n trivial).2.2.1,hstill n,(hy 0 trivial).2.2.1]

/-- A reading `S` of the state sees every past solution when it sees
the low coefficient of every slowly growing past orbit. -/
theorem Visible.of_state {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {T : H →L[ℝ] H}
    {f : E →L[ℝ] H} {R : H →L[ℝ] E} {S : H →L[ℝ] G} {X : ℕ → E →L[ℝ] H} {M : ℕ → E →L[ℝ] E}
    {O : ℕ → E →L[ℝ] G} {c C γ : ℝ} (hγ : 0 ≤ γ) (hc : γ < c)
    (hT : ∀ y : ℤ → H, (∀ n ≤ 0, y (n+1) = T (y n)) →
      (∃ B : ℝ, ∀ n ≤ 0, ‖y n‖ ≤ B*exp (γ*n.natAbs)) → (∀ n ≤ 0, S (y n) = 0) → R (y 0) = 0)
    (hX : ∀ l, ‖X l‖ ≤ C*exp (-(c*l))) (hM : ∀ l, M l = R.comp (X l))
    (hO : ∀ l, O l = S.comp (X l)) (hzero : X 0 = T.comp f)
    (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (M l))) : Visible M O γ := by
  intro v hv hfix hread
  obtain ⟨y,B,hy⟩ := state hγ hc hX hM hzero hstep (P := fun n => n ≤ 0)
    (fun _ _ => le_trans) hv hfix
  rw [← (hy 0 le_rfl).2.2.1]
  refine hT y (fun n hn => (hy n hn).1) ⟨B,fun n hn => (hy n hn).2.1⟩ fun n hn => ?_
  obtain ⟨_,_,_,h₁,h₂⟩ := hy n hn
  rw [h₂,ContinuousLinearMap.map_tsum _ h₁,← hread n hn]
  exact tsum_congr fun l => by rw [hO]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
