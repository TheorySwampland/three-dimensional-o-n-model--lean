module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Position
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous spreading of fixed lattice bonds

Extend each displacement coordinate by the upper envelope of integer
cones with unit slope. Adding this extension to twice the original
position preserves distinct sites, including those of the summed bonds.
The direction of every bond stays fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Spread

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Thermal.Dose.Forest

variable {p B R : ℕ} {y : Fin p → LatticeBond}

private def distance (x z : Site) : ℕ := ⌊‖x-z‖⌋₊

private theorem distance_cast (x z : Site) : (distance x z : ℝ) = ‖x-z‖ := by
  obtain ⟨n,hn⟩ := Stiffness.Twist.norm_eq_natCast (x-z)
  rw [distance,hn,Nat.floor_natCast]

private theorem triangle (x z w : Site) :
    distance z w ≤ distance x z + distance x w := by
  have h := norm_sub_le_norm_sub_add_norm_sub z x w
  rw [norm_sub_rev z x] at h
  exact_mod_cast (show (distance z w : ℝ) ≤ (distance x z : ℝ) + distance x w by
    simpa only [distance_cast] using h)

private def height (y : Fin p → LatticeBond) (d : Fin p → Fin 3 → Fin (B+1))
    (x : Site) (j : Fin 3) : ℕ :=
  Finset.univ.sup fun i => (d i j).val - distance x (y i).1

private def shift (y : Fin p → LatticeBond) (d : Fin p → Fin 3 → Fin (B+1))
    (x : Site) : Site := fun j => height y d x j

variable (d : Fin p → Fin 3 → Fin (B+1))

private theorem height_le (y : Fin p → LatticeBond) (x z : Site) (j : Fin 3) :
    height y d x j ≤ height y d z j + distance x z := by
  refine Finset.sup_le fun i hi => ?_
  have h : (d i j).val - distance z (y i).1 ≤ height y d z j :=
    Finset.le_sup (f := fun i => (d i j).val - distance z (y i).1) hi
  have ht := triangle x z (y i).1
  omega

private theorem shift_le (y : Fin p → LatticeBond) (x : Site) :
    ‖shift y d x‖ ≤ (B : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_
  have hh : height y d x j ≤ B := Finset.sup_le fun i _ =>
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (d i j).isLt)
  rw [shift,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hh

private theorem shift_lip (y : Fin p → LatticeBond) (x z : Site) :
    ‖shift y d x - shift y d z‖ ≤ ‖x-z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [Pi.sub_apply,shift,shift,Int.norm_eq_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    abs_sub_le_iff]
  have hh (a b : Site) : (height y d a j : ℝ) - height y d b j ≤ ‖a-b‖ := by
    rw [← distance_cast,sub_le_iff_le_add,add_comm]
    exact_mod_cast height_le d y a b j
  exact ⟨hh x z,(hh z x).trans_eq (norm_sub_rev z x)⟩

private theorem shift_mark (hs : ∀ i j, i ≠ j → (B:ℝ) ≤ ‖(y i).1 - (y j).1‖)
    (i : Fin p) (j : Fin 3) : shift y d (y i).1 j = (d i j).val := by
  suffices h : height y d (y i).1 j = (d i j).val from congrArg Nat.cast h
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    by_cases hk : i = k
    · subst k
      exact Nat.sub_le ..
    have he : B ≤ distance (y i).1 (y k).1 := by
      exact_mod_cast (show (B : ℝ) ≤ distance (y i).1 (y k).1 by
        rw [distance_cast]
        exact hs i k hk)
    exact le_trans (Nat.sub_eq_zero_of_le ((Nat.le_of_lt_succ (d k j).isLt).trans he)).le
      (Nat.zero_le _)
  have hm := Finset.le_sup (s := Finset.univ)
    (f := fun k => (d k j).val - distance (y i).1 (y k).1) (Finset.mem_univ i)
  simpa only [height,distance,sub_self,norm_zero,Nat.floor_zero,tsub_zero] using hm

private def place (y : Fin p → LatticeBond) (d : Fin p → Fin 3 → Fin (B+1))
    (x : LatticeBond) : LatticeBond :=
  (x.1 + x.1 + shift y d x.1,x.2)

private theorem doubled (x : Site) : ‖x‖ ≤ ‖x+x‖/2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [le_div_iff₀ two_pos]
  refine le_trans ?_ (norm_le_pi_norm (x+x) j)
  rw [Pi.add_apply,Int.norm_eq_abs,Int.norm_eq_abs,Int.cast_add,← two_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),mul_comm]

private theorem injective (y : Fin p → LatticeBond) : Function.Injective (place y d) := by
  intro x z hx
  have he : x.1 + x.1 + shift y d x.1 = z.1 + z.1 + shift y d z.1 := congrArg Prod.fst hx
  have hh : shift y d x.1 - shift y d z.1 = -((x.1-z.1)+(x.1-z.1)) := by
    linear_combination (norm := abel) he
  have hn := shift_lip d y x.1 z.1
  rw [hh,norm_neg] at hn
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hn,norm_nonneg (x.1-z.1),doubled (x.1-z.1)])))
    (show (place y d x).2 = (place y d z).2 from congrArg Prod.snd hx)

private theorem inside (M : ℕ) (hb : B ≤ R) (x : LatticeBond) (hx : x ∈ domain M R) :
    place y d x ∈ domain (2*M+2) R := by
  have h := Critical.mem_box_norm.mp (Finset.mem_product.mp hx).1
  refine Finset.mem_product.mpr ⟨Critical.mem_box_norm.mpr ?_,Finset.mem_univ _⟩
  change ‖x.1 + x.1 + shift y d x.1‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  push_cast at h ⊢
  linarith only [h,norm_add_le x.1 x.1,shift_le d y x.1,(Nat.cast_le.mpr hb : (B:ℝ) ≤ R)]

private theorem gap_le (y : Fin p → LatticeBond) (x z : LatticeBond) :
    gap (place y d x) (place y d z) ≤ 3 * gap x z := by
  unfold gap place
  dsimp only
  rw [add_sub_add_comm,add_sub_add_comm]
  refine (add_le_add_right (norm_add_le _ _) _).trans ?_
  linarith only [norm_add_le (x.1-z.1) (x.1-z.1),shift_lip d y x.1 z.1]

theorem maps (M : ℕ) (hb : B ≤ R)
    (hs : ∀ i j, i ≠ j → (B:ℝ) ≤ ‖(y i).1 - (y j).1‖) :
    ∃ F : (Fin p → Fin 3 → Fin (B+1)) → LatticeBond → LatticeBond,
      Function.Injective (fun d => F d ∘ y) ∧ ∀ d, Function.Injective (F d) ∧
        (∀ x ∈ domain M R, F d x ∈ domain (2*M+2) R) ∧
        ∀ x z, gap (F d x) (F d z) ≤ 3 * gap x z := by
  refine ⟨place y,?_,fun d => ⟨injective d y,inside d M hb,gap_le d y⟩⟩
  intro d e he
  funext i j
  have hh := congrArg (fun f : Fin p → LatticeBond => (f i).1 j) he
  change (y i).1 j + (y i).1 j + shift y d (y i).1 j =
    (y i).1 j + (y i).1 j + shift y e (y i).1 j at hh
  rw [shift_mark d hs,shift_mark e hs] at hh
  exact Fin.ext (by exact_mod_cast add_left_cancel hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Spread
end
