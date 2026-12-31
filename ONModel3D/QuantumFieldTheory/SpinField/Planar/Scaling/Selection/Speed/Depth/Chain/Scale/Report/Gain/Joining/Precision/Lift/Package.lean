module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Reserve
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Constructions

/-! Pair the genuine activity and the free correction on the
same support. They share a single attachment charge and have
the prescribed unmarked projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open Acceleration.Register (Geometry Packet title output title_singleton singleton_connected reads)
open Translation.Packet (packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {x y : Site} {A M X : Finset Site}
    {D S V : Finset (Finset Site)}

open Activity Real

variable {B E : Type} [Fintype B] [NormedAddCommGroup E]
    {G : Finset Site → Type} [∀ X, NormedAddCommGroup (G X)]
    (d : ∀ X, Activity B (G X) X) (C : Site → B → E)
    {a K L : ℝ}

def package (m : ℕ) (M : Finset Site) (d : ∀ X, Activity B (G X) X)
    (C : Site → B → E) (X : Finset Site) : Activity B (G X × E) X :=
  fun c => (d X c,reserve m M C X c)

theorem package_sum (h : ∀ y ∈ M, ∑ a, C y a = 0) (m : ℕ) (X : Finset Site) :
    ∑ c, package m M d C X c = (∑ c, d X c,0) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  rw [Prod.snd_sum]
  exact reserve_sum _ h _ _

theorem package_bound (m : ℕ) (M X : Finset Site) :
    size (package m M d C X) ≤ size (d X) + size (reserve m M C X) := by
  unfold size
  rw [← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem reserve_bound (hL : 0 ≤ L) (hc : ∀ y ∈ M, size (C y) ≤ L)
    (m : ℕ) (X : Finset Site) (a : ℝ) :
    size (reserve m M C X) * exp (a*(X.card-1:ℕ)) ≤ L := by
  by_cases hx : X ∈ M.image (marker m)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [reserve_eq C hy m,show (marker m y).card = 1 from card_singleton _,Nat.sub_self,Nat.cast_zero,
      mul_zero,exp_zero,mul_one]
    exact (Fintype.sum_equiv (markerEquiv B m y) (fun c => ‖C y (markerEquiv B m y c)‖) (fun x => ‖C y x‖) (fun _ => rfl)).trans_le (hc _ hy)
  simpa only [reserve_zero C hx,size,Pi.zero_apply,norm_zero,sum_const_zero,zero_mul] using hL

theorem package_cost (hd : size (d X) * exp (a*(X.card-1:ℕ)) ≤ K)
    (hL : 0 ≤ L) (hc : ∀ y ∈ M, size (C y) ≤ L) (m : ℕ) :
    size (package m M d C X) * exp (a*(X.card-1:ℕ)) ≤ K + L := by
  refine (mul_le_mul_of_nonneg_right (package_bound d C m M X) (exp_pos _).le).trans ?_
  rw [add_mul]
  exact add_le_add hd (reserve_bound C hL hc _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
