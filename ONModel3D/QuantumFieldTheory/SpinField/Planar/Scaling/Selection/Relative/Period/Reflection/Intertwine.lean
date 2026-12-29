module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Inverse

/-! The derivative on letter patterns and the logarithm of the observed
step have the same marked insertions in the two frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Measured Module UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (Jet inducedGroup inducedSpace RealJet QuotientRing)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n} {D : Operator ι n}
    {K : ι → Column ι n} {τ : ℝ}

theorem Frame.step (h : Frame ψ D K) (v : Column ι n) :
    columns K (Axis.advance ψ v) = (1+D) (columns K v) := by
  rw [Axis.advance,LinearMap.add_apply,LinearMap.add_apply,one_apply_eq_self,one_apply_eq_self,map_add]
  refine congrArg (columns K v + ·) ?_
  change columns K (∑ i, v i • Axis.derivative ψ i) = D (∑ i, v i • K i)
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,← h.period]
  rfl

theorem Frame.rate (h : Frame ψ D K) (τ : ℝ) (v : Column ι n) :
    columns K (Axis.rate τ (Axis.advance ψ) v) = Axis.rate τ (1+D) (columns K v) := by
  let _ := inducedGroup (Column ι n)
  let _ := inducedSpace (Column ι n)
  let A := ((Axis.advance ψ).restrictScalars ℝ).toContinuousLinearMap
  let B := ((1+D).restrictScalars ℝ).toContinuousLinearMap
  let P := ((columns K).restrictScalars ℝ).toContinuousLinearMap
  have he : ∀ u : Column ι n, P (A u) = B (P u) := h.step
  exact Ward.generator_intertwine τ (n+1) (p := P) (U := A) (V := B) he v

theorem Frame.iterate (h : Frame ψ D K) (τ : ℝ) (i : ι) (a : ℕ) :
    ((Axis.rate τ (1+D))^a) (K i) =
      columns K (((Axis.rate τ (Axis.advance ψ))^a) (Axis.unit i)) := by
  induction a with
  | zero =>
    rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    funext j
    simp [columns_apply,Axis.unit,Pi.single_apply,ite_mul]
  | succ a ih =>
    simp only [pow_succ',mul_apply_eq_comp,ih,h.rate]

variable {H Q B : Table ι (QuotientRing ι F M)}

omit [DecidableEq ι] in
theorem unmark (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (hu : pull H Q = B) (u v : Column ι n) :
    Axis.pair (project ψ Q) (columns (project ψ H) u) (columns (project ψ H) v) =
      Axis.pair (project ψ B) u v := by
  change Axis.pair (project ψ Q) (∑ i, u i • project ψ H i) (∑ j, v j • project ψ H j) =
    ∑ i, ∑ j, u i * v j * project ψ B i j
  rw [← hu]
  simp only [map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp (x : Jet ℂ n) (a b : Column ι n) :
      Axis.pair (project ψ Q) (x • a) b = x * Axis.pair (project ψ Q) a b := by
    change (∑ i, ∑ j, (x • a) i * b j * project ψ Q i j) =
      x * ∑ i, ∑ j, a i * b j * project ψ Q i j
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [hp,pair_smul,← pair_project]
  change u i * ((ψ (pull H Q i j)).val * v j) = u i * v j * (ψ (pull H Q i j)).val
  ring

theorem Frame.marked {P : ℕ → Table ι (QuotientRing ι F M)} (hf : Frame ψ D (project ψ H))
    (hq : ∀ i j, (∑ t, H i t * Q t j) = if i = j then 1 else 0)
    (h : Marked τ (Axis.advance ψ) Axis.unit (fun s => project ψ (P s))) :
    Marked τ (1+D) (project ψ H) (fun s => project ψ (pull Q (P s))) := by
  intro i j a b hab L
  refine (h i j a b hab L).congr fun s => ?_
  simp only [hf.iterate,unmark ψ (pull_cancel (P s) hq)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
