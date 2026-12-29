module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Sequence

/-! Every layer in the actual moving interval uses the same physical
chain. A restart can be placed at any preceding layer of this interval,
and the two central readings at successive times coincide exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Asymptotics Filter Reference
open Meet.Resolvent (interval member)
open Meet.Weight (actual)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {P : ℕ → Prop} (K : Channel b A) (q : ℕ → Letters A)
    {l : Filter ℕ} {w D : ℕ → ℝ}

theorem iterate {a j : ℕ} (h : ∀ m, a ≤ m → m < a+j → P m) :
    run P K q (a+j) = K.push^[j] (run P K q a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc,run,ite_eq_left (h _ (by omega) (by omega)),
      Function.iterate_succ_apply',ih (fun m hm hm' => h m hm (by omega))]

variable (h : Common l w D) (hw : Meet.PositiveScale l w) (hP : ∀ᶠ n in l, P n)
include h hw hP

theorem segment (L : ℕ) :
    ∀ᶠ n in l, ∀ i ∈ interval (L * actual w D n), ∀ j ∈ interval (L * actual w D n),
      i ≤ j → orbit P K q n j = K.push^[(j-i).toNat] (orbit P K q n i) := by
  filter_upwards [h.contains hw hP L] with n hn i hi j hj hij
  have hb : L * actual w D n < reach P n := (Nat.cast_lt (α := ℝ)).mp (by
    rw [Nat.cast_mul]; exact hn)
  have hl := hb.trans_le (reach_le_index _ _)
  rw [member] at hi hj
  have he : move j n = move i n + (j-i).toNat := by unfold move; omega
  unfold orbit
  rw [he]
  refine iterate K q fun m hm hm' => inside (n := n) (lt_of_le_of_lt ?_ hb)
  unfold move at hm hm'
  unfold Nat.dist
  omega

theorem fixed_steps :
    ∀ᶠ n in l, ∀ j ≤ actual w D n, run P K q n = K.push^[j] (run P K q (n-j)) := by
  filter_upwards [h.contains hw hP 1] with n hn j hj
  rw [one_mul] at hn
  have hb := Nat.cast_lt.mp hn
  have hl := hb.trans_le (reach_le_index _ _)
  have hi : ∀ m, n-j ≤ m → m < n-j+j → P m := by
    intro m hm hm'
    apply inside (n := n)
    unfold Nat.dist
    omega
  simpa only [Nat.sub_add_cancel (show j ≤ n from by omega)] using iterate K q hi

omit h hw hP in
theorem restart_error {X : Type*} (D : Detector A X) [NormedAddCommGroup X] [NormedSpace ℝ X] (N : ℕ) :
    (fun n => D.read (orbit P K q (n+1) 0) - D.read (orbit P K q n 1)) =O[l]
      fun n => w n ^ N := by
  simp only [next,sub_self]
  exact isBigO_zero _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
