module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The receiving copy has one of two forms. A sampled partner leaves
one arbitrary positive end. A center partner leaves a prescribed double
charge, with a price independent of all other positive centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Bridge.Arm
open Component (value value_nonneg)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    {D : Finset Site} {P : Site → V} {X Y n : List V} {k : ℕ}
    {H f : ℝ} {g : V → ℝ}

theorem accept (hH : 0 ≤ H) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : X.length = Y.length + 1) (hn : n.length ≤ 1) (hk : X.length = k+1)
    (hm : ∀ x ∈ X, R.moment x 1 ≤ f)
    (hp : ∀ x ∈ X, sample R D P 1 (evaluation x) ≤ H)
    (ha : ∀ z ∈ X, sample R D P 1 (evaluation z ^ 2) ≤ D.card * g z)
    (hb : ∀ z ∈ X, f * sample R D P 2 (evaluation z ^ 2) ≤ H * (D.card * g z)) :
    ∃ z X', X.Perm (z :: X') ∧
      value R X Y [] n * sample R D P (k+1) (labels X) ≤
        ((k:ℝ)+1) * (k+2).factorial * H^k *
          (f * (∑ y : ↥D, value R X Y [] (P y :: n)) + D.card * (g z * value R X' Y [z] n)) := by
  classical
  let T := fun z => g z * value R X Y [] (z :: n)
  have he : X.toFinset.Nonempty := by
    have hx' : X ≠ [] := by intro h; simp [h] at hk
    cases X with
    | nil => contradiction
    | cons a L => exact ⟨a,List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image X.toFinset T he
  obtain ⟨L,U,hzu⟩ := List.append_of_mem (List.mem_toFinset.mp hz)
  have hz' : X.Perm (z :: (L ++ U)) := by rw [hzu]; exact List.perm_middle
  let A := ((k+2).factorial:ℝ) * H^k
  have hA : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ (D.card:ℝ) := Nat.cast_nonneg _
  have hw (w : V) (h : w ∈ X) :
      value R X Y [] (w :: n) * sample R D P (k+1) (labels X * evaluation w) ≤
        A * D.card * T z := by
    have hn' : 0 ≤ D.card * g w := mul_nonneg hd (hg w)
    refine (mul_le_mul_of_nonneg_left (reserve R hH hf hn' hk hm hp h (ha w h) (hb w h))
      (value_nonneg ..)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmax w (List.mem_toFinset.mpr h)) (mul_nonneg hA hd))
    unfold A T
    exact le_of_eq (by ring)
  have ht := legSum_mono hw
  rw [legSum_const,hk,Nat.cast_add,Nat.cast_one] at ht
  have hq := mul_le_mul_of_nonneg_left (single R hH hf hk hm hp)
    (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1)
      (Finset.sum_nonneg (s := Finset.univ)
        (fun y : ↥D => fun _ => value_nonneg R X Y [] (P y :: n))))
  refine ⟨z,L++U,hz',(sum_transfer R D P hx hn hk).trans ((add_le_add ht hq).trans_eq ?_)⟩
  unfold A T
  rw [remove_center R hz']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
