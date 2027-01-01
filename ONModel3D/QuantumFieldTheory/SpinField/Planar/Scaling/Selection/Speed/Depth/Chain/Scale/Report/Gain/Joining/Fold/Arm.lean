module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Finite

/-! Sum the finite physical approximations at a common depth for
each fixed degree and accuracy. This turns the finite arm calculation
into equality of the full series up to negligible diagonal errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

variable {l : Filter ℕ} {w : ℕ → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {c : ℝ} {D : Family ℕ X E} {J : ℕ → ℕ}
    {U : Family ℕ X (Flow.Column X K)} {V : Family ℕ X (Flow.Seq (Flow.Column X K))}

open Finset

def arm_sum (m : ℕ → E →L[ℝ] K →L[ℝ] K)
    (D : Family ℕ X E) (V : Family ℕ X Y) (J : ℕ → ℕ) (n : ℕ) (z : ℕ × X) : C :=
  ∑ i ∈ range (n+1), partial_arm m (J z.1)
    (D z.1 i (fun _ => z.2)) (V z.1 (n-i) (fun _ => z.2))

def FiniteArms (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ → E →L[ℝ] K →L[ℝ] K)
    (D : Family ℕ X E) (V : Family ℕ X Y) (U : Family ℕ X C) : Prop :=
  ∀ n N : ℕ, ∃ J : ℕ → ℕ, ((fun t => (1/2:ℝ)^(J t)) =O[l] fun t => w t ^ N) ∧
    (fun z : ℕ × X => U z.1 n (fun _ => z.2) - arm_sum m D V J n z)
      =O[l ×ˢ ⊤] fun z => w z.1 ^ N * ‖z.2‖ ^ n

variable [CompleteSpace K]

theorem FiniteArms.close (hm : ∀ n, ‖m n‖ ≤ (1/2:ℝ)^n*c)
    (hc : Summable (fun n : ℕ => (1/2:ℝ)^n*c))
    (hD : BoundedCoeff l D) (hV : BoundedCoeff l V)
    (h : FiniteArms l w m D V U) :
    Close l w U (Series.apply (Move.read (Flow.gather hm hc) D) V) := by
  intro n N
  obtain ⟨J,hJ,h₀⟩ := h n N
  have h₁ : (fun z : ℕ × X =>
      Series.apply (Move.read (Flow.gather hm hc) D) V z.1 n (fun _ => z.2) -
      arm_sum m D V J n z) =O[l ×ˢ ⊤] fun z => w z.1 ^ N * ‖z.2‖ ^ n := by
    simp only [apply_diag,productTerm,Residue.coeffApply,arm_sum,← sum_sub_distrib]
    exact IsBigO.fun_sum (s := range (n+1)) (A := fun i (z : ℕ × X) =>
      let d := D z.1 i (fun _ => z.2)
      let v := V z.1 (n-i) (fun _ => z.2)
      Flow.gather hm hc d v - partial_arm m (J z.1) d v)
      fun i hi => arm_bound hm hc hD hV N hJ n i (Nat.le_of_lt_succ (mem_range.mp hi))
  exact (h₀.sub h₁).congr_left fun _ => sub_sub_sub_cancel_right _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
