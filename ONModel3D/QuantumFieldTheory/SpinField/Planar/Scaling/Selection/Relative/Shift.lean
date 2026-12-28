module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Shift.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A factorial estimate of just the initial directional words is
equivalent to a realization by an analytic scale with one inverse
gap. The realization here uses affine fields on bounded tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift

open Selection.Scale Terminal Branch BoundedContinuousFunction

variable {ι α : Type} {C : ℝ} {y : List ι → ℂ}

theorem affine_bound {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {A : Y} {U : X → Y} (ha : ‖A‖ ≤ C) (hu : ∀ x, ‖U x‖ ≤ C * ‖x‖) (t : List X) :
    ‖affine A U t‖ ≤ C * weight 1 t := by
  match t with
  | [] => simpa [affine,weight] using ha
  | [x] => simpa [affine,weight] using hu x
  | x :: z :: t =>
    have ht : 0 ≤ weight 1 t := by
      induction t with
      | nil => rw [weight]; exact zero_le_one
      | cons _ _ h => rw [weight]; exact mul_nonneg (by positivity) h
    change ‖(0:Y)‖ ≤ C * weight 1 (x :: z :: t)
    rw [norm_zero,weight,weight]
    exact mul_nonneg ((norm_nonneg _).trans ha) (by positivity)

section Table

variable [TopologicalSpace (List ι)] [DiscreteTopology (List ι)]
    (hc : 0 < C) (hy : Estimate C y)

def field (a b : ℝ) (i : ι) : List (List ι →ᵇ ℂ) → (List ι →ᵇ ℂ) :=
  affine (table hc hy b [i]) (transfer hc a b i)

theorem field_bound (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (i : ι) (t) :
    ‖field hc hy a b i t‖ ≤ max (C*(2*C)) (4*C)/(b-a) * weight 1 t := by
  apply affine_bound
  · have ht : ‖table hc hy b [i]‖ ≤ C*(2*C) := by
      simpa using table_norm hc hy b [i]
    exact ht.trans ((le_max_left _ _).trans
      (le_div_self (by positivity) (sub_pos.mpr hab) (by linarith)))
  exact fun x => (transfer_norm hc ha hab hb i x).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
      (sub_nonneg.mpr hab.le)) (norm_nonneg _))

def states (a : ℝ) : FieldWord ι (List ι →ᵇ ℂ) :=
  fun _ w => table hc hy a (List.ofFn w)

theorem states_step (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (n : ℕ) (w : Fin (n+1) → ι) :
    states hc hy b (n+1) w = expand (states hc hy a) n (fun i => w i.succ)
      (field hc hy a b (w 0)) := by
  cases n with
  | zero =>
    rw [expand,field,affine,states,List.ofFn_succ,List.ofFn_zero]
  | succ n =>
    rw [field,expand_affine,states,states,List.ofFn_succ,transfer_table hc hy ha hab hb]

theorem read (n : ℕ) (w : Fin n → ι) :
    y (List.ofFn w) = expand (states hc hy 1) n w
      (affine (y []) (fun x : List ι →ᵇ ℂ => x [])) := by
  cases n with
  | zero => rw [List.ofFn_zero,expand,affine]
  | succ n => rw [expand_affine,states,table_nil]

end Table

theorem one_loss {T : Observation ι α} (hg : Growth T) : OneLoss T := by
  let : TopologicalSpace (List ι) := ⊥
  let : DiscreteTopology (List ι) := ⟨rfl⟩
  intro z
  obtain ⟨D,hd,hw⟩ := hg z
  let y := fun w : List ι => T.seed (w.foldl T.shift z)
  have hy : Estimate D y := hw
  refine ⟨fun _ => List ι →ᵇ ℂ,fun _ => inferInstance,states hd hy,field hd hy,
    affine (y []) (fun x : List ι →ᵇ ℂ => x []),1,max (D*(2*D)) (4*D),max D 1,
    one_pos,by positivity,by positivity,field_bound hd hy,states_step hd hy,
    affine_bound ?_ ?_,read hd hy⟩
  · have ht : ‖y []‖ ≤ D := by simpa using hy []
    exact ht.trans (le_max_left _ _)
  exact fun x => (x.norm_coe_le_norm []).trans
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

theorem iff_growth {T : Observation ι α} : OneLoss T ↔ Growth T := ⟨OneLoss.growth,one_loss⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift
end
