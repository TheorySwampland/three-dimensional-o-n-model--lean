module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Tame

/-! Each signed functional left after removing the common
exponential has a polynomial bound in one spatial seminorm. This
bound is uniform in the radius of the omitted region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open Meet.Restart.Layer (region shiftMap rim extension extension_bound extension_local
  extension_norm correction)
open Selection.Return.Local
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field (Model)
open Letter.Period.Local.Control (size_smul)
open Moment (size size_nonneg)
open Insertion.Variation (size_add local_size)
open Magnetic.Word.Density (weight_nonneg weight_mul)
open MeasureTheory Filter Finset
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
local notation "X" => regular v.fixed

open Reference.Action.Series Module
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Local.Control (size_mono)

def Family (v : Model Q Δ m A) (L : ℕ → regular v.fixed → ℝ) :=
  ∃ k p, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∃ d, ∀ D x, L D x ≤ C * stageWeight d D * size v.fixed k p x.val

namespace Family

variable {f g : ℕ → regular v.fixed → ℝ}

theorem mono (hf : Family v f) (h : ∀ D x, g D x ≤ f D x) : Family v g := by
  obtain ⟨k,p,hp,C,hC,d,hd⟩ := hf
  exact ⟨k,p,hp,C,hC,d,fun D x => (h D x).trans (hd D x)⟩

theorem raise (hf : Family v f) :
    ∃ k p, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∃ d, ∀ a ≥ k, ∀ b ≥ p, ∀ t ≥ d,
      ∀ D x, f D x ≤ C * stageWeight t D * size v.fixed a b x.val := by
  obtain ⟨k,p,hp,C,hC,d,hd⟩ := hf
  exact ⟨k,p,hp,C,hC,d,fun _ ha _ hb _ ht D x => (hd D x).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Density.weight_le ht _) hC)
      (size_mono hp hb ha _) (size_nonneg ..) (mul_nonneg hC (weight_nonneg ..)))⟩

theorem add (hf : Family v f) (hg : Family v g) : Family v (fun D x => f D x + g D x) := by
  obtain ⟨k,p,hp,C,hC,d,hd⟩ := hf.raise
  obtain ⟨j,q,_,B,hB,c,hc⟩ := hg.raise
  refine ⟨max k j,max p q,hp.trans (le_max_left ..),C+B,add_nonneg hC hB,max d c,fun D x => ?_⟩
  rw [add_mul,add_mul]
  exact add_le_add (hd _ (le_max_left ..) _ (le_max_left ..) _ (le_max_left ..) D x)
    (hc _ (le_max_right ..) _ (le_max_right ..) _ (le_max_right ..) D x)

theorem sum {ι : Type*} {S : Finset ι} {F : ι → ℕ → regular v.fixed → ℝ}
    (h : ∀ i ∈ S, Family v (F i)) : Family v (fun D x => ∑ i ∈ S, F i D x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,2,le_rfl,0,le_rfl,0,fun _ _ => by simp⟩
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem at_product {L : Dual ℝ (regular v.fixed)} (hL : Letter.Packet.Controlled L)
    {z : ℕ → regular v.fixed} (hz : Tame v z) : Family v (fun D x => ‖L (times (z D) x)‖) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := hL
  obtain ⟨B,hB,b,hb⟩ := hz (k+1) (2*p) (by omega)
  refine ⟨k+1,2*p,by omega,C*(4*2^k)*B,by positivity,b,fun D x => ?_⟩
  refine (h _).trans (mul_le_mul_of_nonneg_left (Product.times_size v k hp _ _) hC
    |>.trans ?_)
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_assoc B]
  exact mul_le_mul_of_nonneg_right (hb D) (size_nonneg v.fixed (k+1) (2*p) x.val)

end Family

theorem family {r : ℕ} (s : Setup v r) (d : Fin r →₀ ℕ) :
    Family v (fun D x => ‖term d (law s D) x‖) := by
  simp only [law,lift_term,LinearMap.sum_apply]
  refine Family.mono (Family.sum (S := Finset.HasAntidiagonal.antidiagonal d)
    (F := fun b D x => ‖term b.2 s.dynamics.Q
      (times ((reverseFactor s D).entry b.1) x)‖) ?_) fun _ _ => norm_sum_le _ _
  exact fun b _ => Family.at_product (Letter.Period.Local.Control.coefficient s b.2)
    (tame_reverse s b.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
