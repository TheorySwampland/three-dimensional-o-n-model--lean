module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

/-! Transfer rules for the unexpanded vertical field. Convergence of a
table includes all shifts of its external labels. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (mix SummableAt)

variable {I E : Type} [Fintype I] {v : I → ℝ} {F G H J : Table I}

structure Transfer (v : I → ℝ) (F G : Table I) : Prop where
  conv : Converges v F
  eq : lift v F = G

theorem Transfer.add (h : Transfer v F G) (k : Transfer v H J) :
    Transfer v (F + H) (G + J) :=
  ⟨h.conv.add k.conv, by rw [← h.eq, ← k.eq]; exact h.conv.lift_add k.conv⟩

theorem Transfer.mul (h : Transfer v F G) (c : ℝ) :
    Transfer v (fun p n s t => c * F p n s t) (fun p n s t => c * G p n s t) :=
  ⟨h.conv.const_mul c, by rw [← h.eq]; exact h.conv.lift_const_mul c⟩

theorem Transfer.shift (h : Transfer v F G) (x y z u : I → ℕ) :
    Transfer v (fun p n s t => F (p + x) (n + y) (s + z) (t + u))
      (fun p n s t => G (p + x) (n + y) (s + z) (t + u)) :=
  ⟨h.conv.shift x y z u, by rw [← h.eq]; exact lift_shift ..⟩

theorem Transfer.pairs {A B : I → I → Table I} (w : I → ℝ)
    (h : ∀ i j, Transfer v (A i j) (B i j)) :
    Transfer v (Truncate.pairs w A) (Truncate.pairs w B) := by
  have ha := fun i j => (h i j).conv
  exact ⟨Converges.pairs w ha, (lift_pairs w ha).trans
    (congrArg (Truncate.pairs w) (funext fun i => funext fun j => (h i j).eq))⟩

variable [Fintype E] (g : Graph I E)

theorem Transfer.cutP [DecidableEq I] (h : Transfer v F G) (i : I) :
    Transfer v (Truncate.cutP g 0 i F) (Truncate.cutP g v i G) :=
  ⟨h.conv.cutP g i, by rw [← h.eq]; exact h.conv.lift_cutP g i⟩

theorem Transfer.cutN [DecidableEq I] (h : Transfer v F G) (i : I) :
    Transfer v (Truncate.cutN g 0 i F) (Truncate.cutN g v i G) :=
  ⟨h.conv.cutN g i, by rw [← h.eq]; exact h.conv.lift_cutN g i⟩

private theorem bounded {F : Group.Payoff I} {w : I → ℝ} (h : ∀ a b, |F a b| ≤ 1) :
    |mix w F| ≤ mix |w| (fun _ _ => 1) :=
  Group.abs_mix_le_of_le (SummableAt.const _ 1) h

variable (v w : I → ℝ)

theorem transfer_bare : Transfer v (bare g) (counted g v) where
  conv p n s t := summable_joint g v p n s t
  eq := funext fun p => funext fun n => funext fun s => funext fun t =>
    (counted_mix g v p n s t).symm

theorem transfer_counted : Transfer v (counted g w) (counted g (v+w)) where
  conv p n s t := SummableAt.of_bounded v (fun _ _ => by
    rw [counted_mix]
    exact bounded (abs_joint_le_one g _ _ _ _))
  eq := funext fun p => funext fun n => funext fun s => funext fun t =>
    (counted_add_mix g v w p n s t).symm

theorem transfer_leaf (hv : 0 ≤ v) (hw : 0 ≤ w) (h l : I → ℕ) :
    Transfer v (leaf g w h l) (fun p n s t => Star.reading g v w hv hw p n s t h l) where
  conv p n s t := SummableAt.of_bounded v (C := mix |w| (fun _ _ => 1)) fun _ _ => by
    apply bounded
    intro a b
    simp only [abs_mul, abs_of_nonneg (residual_nonneg ..)]
    exact (mul_le_of_le_one_left (residual_nonneg ..)
      ((mul_le_of_le_one_left (residual_nonneg ..) (residual_le_one g le_rfl _ _)).trans
        (residual_le_one g le_rfl _ _))).trans (residual_le_one g le_rfl _ _)
  eq := funext fun p => funext fun n => funext fun s => funext fun t =>
    (Star.reading_mix g v w hv hw p n s t h l).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
