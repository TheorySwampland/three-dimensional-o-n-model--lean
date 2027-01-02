module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Inverse

/-! Read the two parts of the bordered solution, retaining the signed color on both the input and the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Finset Network Network.Flow
open Slot (Block)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] {m : ℕ}
    {T : Block κ} {π : Equiv.Perm (Fin m)} {σ : Fin m → ℝ}

def insert (x : κ → ℝ) : (κ ⊕ Fin m) → ℝ := Sum.elim x (fun _ => 0)

theorem insert_turn (x : κ → ℝ) :
    outside T π σ (insert x) = insert (T x) := by
  funext i
  cases i with
  | inl i => rfl
  | inr j =>
    obtain ⟨a,rfl⟩ := π.surjective j
    rw [outside_right]
    exact mul_zero _

def solve (K : Block (κ ⊕ Fin m)) (x : κ → ℝ) := K (insert x)

theorem solve_apply (K : Block (κ ⊕ Fin m)) (x : κ → ℝ) (i) :
    solve K x i = ∑ j, entry i (.inl j) K * x j := by
  rw [solve,apply_eq_sum,Fintype.sum_sum_type]
  simp only [insert,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,add_zero]

variable {K : Block (κ ⊕ Fin m)} {x y : κ → ℝ} {ε : ℝ}

theorem solution (h : Commute (outside T π σ) K) (hx : T x = ε • y) :
    outside T π σ (solve K x) = ε • solve K y := by
  have he := congrArg (fun M : Block (κ ⊕ Fin m) => M (insert x)) h.eq
  change outside T π σ (K (insert x)) = K (outside T π σ (insert x)) at he
  have hs : insert (m := m) (ε • y) = ε • insert y := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (smul_zero ε).symm
  rw [solve,he,insert_turn,hx,hs,map_smul]
  rfl

theorem vector (h : Commute (outside T π σ) K) (hx : T x = ε • y) :
    T (fun i => solve K x (.inl i)) = ε • (fun i => solve K y (.inl i)) :=
  funext fun i => congrFun (solution h hx) (.inl i)

theorem point (h : Commute (outside T π σ) K) (hx : T x = ε • y)
    (hs : ∀ j, σ j * σ j = 1) (a : Fin m) :
    solve K x (.inr a) = ε * σ a * solve K y (.inr (π a)) := by
  have he := congrFun (solution h hx) (.inr (π a))
  rw [outside_right,Pi.smul_apply,smul_eq_mul] at he
  rw [mul_comm ε, mul_assoc,← he,← mul_assoc,hs,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
