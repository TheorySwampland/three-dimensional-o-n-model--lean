module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Realize

/-! The terminal estimate uses the coarse radius of the translated
support, while the supremum price uses the original word. A shift
inside one terminal cell therefore incurs no growing spatial cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical NonGaussian StatisticalMechanics MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit Meet.Restart
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Letter.Packet.Field
open scoped Classical

private theorem moved_box {n r : ℕ} {z : Site} (hz : z ∈ box r) :
    move z (box n) ⊆ box (r+n) := by
  intro y hy
  rw [mem_move_box] at hy
  refine mem_box_norm.mpr ?_
  refine (norm_le_norm_sub_add y z).trans ?_
  rw [Nat.cast_add,add_comm (r:ℝ)]
  exact add_le_add hy (mem_box_norm.mp hz)

private theorem coarse_radius (n R : ℕ) : Tree.radius (R+n) R ≤ n+2 := by
  unfold Tree.radius
  have hw := width_pos R
  have hb : R ≤ width R := by simp [width]; omega
  have hn : n ≤ n*width R := le_mul_of_one_le_right (Nat.zero_le _) hw
  have hs : R+n ≤ (n+1)*width R := by rw [Nat.succ_mul]; omega
  exact Nat.succ_le_succ ((ceilDiv_le_iff_le_mul hw).mpr (by simpa only [Nat.mul_comm (width R)] using hs))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def ShiftedTail (v : Model Q Δ m A) : Prop :=
  ∃ H : ℕ, ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧
    ∀ (s n : ℕ) (z : Site), 1 ≤ s → z ∈ box (radius m s) →
      ∀ (f : (↥(box n) → A) → ℝ) (j : ℕ), cutoff H (n+1) < j →
        let X := (Hilbert.tests v.q).expand (box n) f
        let Y := (step v.fixed ^ s) (Layer.translate v.homogeneous z X)
        ‖(source v.fixed).slice cubes j Y‖ ≤ C * ((j+1:ℝ)*r^j) * ‖X‖

set_option maxHeartbeats 650000 in
theorem shifted_tail (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A),
      Tagged.Visits ν δ v.interior v.q → ShiftedTail v := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := Meet.Terminal.residual hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ Q Δ m v hv
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  obtain ⟨B,hB,hprice⟩ := Meet.Terminal.price v.fixed
  obtain ⟨H,hpay⟩ := Meet.Terminal.pays B hc
  refine ⟨H,Real.exp (-c/2),C,Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),hC.le,?_⟩
  intro s n z hs hz f j hj X Y
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hb := hpay.before hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [add_comm 2] at hj hb ⊢
  let R := Tree.extent m t
  have hZ : z ∈ box R := by
    rwa [show t.succ = t+1 by rfl,radius_extent] at hz
  let S := move z (box n)
  let N := R+n
  have hsupp : S ⊆ box N := moved_box hZ
  let a (x : ↥(box N) → A) := f (Meet.Reading.project hsupp x ∘ moveIndex z (box n))
  have hX : Layer.translate v.homogeneous z X = (Hilbert.tests v.q).expand (box N) a := by
    rw [Layer.translate_expand,(Hilbert.tests v.q).expand_refine hsupp]
    rfl
  let M := Real.exp (B*((n:ℝ)+2)^3) * ‖X‖
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have ha (x : ↥(box N) → A) : |a x| ≤ M := by
    refine (hprice n f _).trans ?_
    have hn : ((n:ℝ)+1)^3 ≤ ((n:ℝ)+2)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hB)) (norm_nonneg _)
  have hR : Tree.radius N R ≤ n+2 := coarse_radius n R
  have hR' : 1 ≤ Tree.radius N (Tree.extent m t) := Nat.succ_pos _
  have hm : Tree.radius N R ≤ j := by omega
  have he := h v.interior v.fixed t N j a M hM ha hm (fun hx => hv t j (by omega))
  dsimp only at he
  rw [← hX] at he
  change ‖Y - (source v.fixed).localize (box j) Y‖ ≤
    C * (1+(j:ℝ)) * Real.exp (-(c*((j:ℝ)-Tree.radius N R))) * M at he
  have ht : ‖(source v.fixed).slice cubes (j+2) Y‖ ≤
      ‖Y - (source v.fixed).localize (box j) Y‖ := slice_bound v.fixed (j+1) Y
  refine (ht.trans he).trans ?_
  have hend := hpay.absorb hc hC.le (n := n+1) (m := Tree.radius N R)
    (by omega : Tree.radius N R ≤ n+1+1) hj (norm_nonneg X)
  simpa only [M,Nat.cast_add,Nat.cast_one,add_assoc,mul_assoc,show (1:ℝ)+1=2 by norm_num] using hend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
