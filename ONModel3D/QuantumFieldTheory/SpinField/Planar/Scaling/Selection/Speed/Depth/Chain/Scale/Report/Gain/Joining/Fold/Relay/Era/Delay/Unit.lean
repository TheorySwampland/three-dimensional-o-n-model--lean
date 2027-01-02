module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Arms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Evaluate the measured convolution on unit directions and restore both homogeneous factors, including the zeroth degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay

open Filter Asymptotics Finset Meet Network Selection.Path Selection.Path.Series
open Real (exp)
open scoped Classical Topology

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {w J : ℕ → ℝ} {b D M s k j : ℕ}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

theorem jet_scale (f : X → ℝ) (x : X) (t : ℝ) (q : ℕ) :
    jetValue f q (t • x) = t^q * jetValue f q x := by
  have h := (iteratedFDeriv ℝ q f 0).map_smul_univ (fun _ => t) (fun _ => x)
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  rw [jetValue,jetValue,h]
  simp only [smul_eq_mul]
  ring

theorem column_scale (P : FormalMultilinearSeries ℝ X (Flow.Column X (ι → ℝ)))
    (q : ℕ) (x y : X) (c : ι) (t v : ℝ) :
    P q (fun _ => t • x) (v • y) c = t^q*v * P q (fun _ => x) y c := by
  rw [Whitney.diagonal P x t q]
  simp only [smul_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem normalize_le (x : X) : ‖NormedSpace.normalize x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  exact (NormedSpace.norm_normalize h).le

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Family ℕ X (Meet.Resolvent.Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (d : ℕ → ℕ)

theorem homogeneous (s k : ℕ) (x y : X) (c : ι) (t v : ℝ) :
    Lag.Clock.actualArms B u R p U d s k (t • x) (v • y) c =
      t^k*v * Lag.Clock.actualArms B u R p U d s k x y c := by
  unfold Lag.Clock.actualArms
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [jet_scale,column_scale]
  have hp : t^i*t^(k-i) = t^k := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  conv_rhs => rw [← hp]
  ring

theorem unrestricted (s k : ℕ) {A z : ℝ}
    (h : ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 → ∀ c : ι,
      |U 0 s k (fun _ => x) y c - Lag.Clock.actualArms B u R p U d s k x y c| ≤ A*‖z‖)
    (x y : X) (c : ι) :
    |U 0 s k (fun _ => x) y c - Lag.Clock.actualArms B u R p U d s k x y c| ≤
      A * ‖z * ‖x‖^k‖ * ‖y‖ := by
  let a := NormedSpace.normalize x
  let e := NormedSpace.normalize y
  have h₁ := column_scale (U 0 s) k a e c ‖x‖ ‖y‖
  have h₂ := homogeneous B u R p U d s k a e c ‖x‖ ‖y‖
  rw [show ‖x‖ • a = x from NormedSpace.norm_smul_normalize x,
    show ‖y‖ • e = y from NormedSpace.norm_smul_normalize y] at h₁ h₂
  rw [h₁,h₂,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖^k*‖y‖)]
  refine (mul_le_mul_of_nonneg_left (h a (normalize_le x) e (normalize_le y) c)
    (by positivity : 0 ≤ ‖x‖^k*‖y‖)).trans_eq ?_
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
