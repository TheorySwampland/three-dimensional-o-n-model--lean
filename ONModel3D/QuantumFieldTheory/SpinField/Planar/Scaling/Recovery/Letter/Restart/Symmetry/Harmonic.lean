module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Rule

/-! The private coin flips and the signs of their readings transform
together. Reindexing every trial by the same signed permutation moves
the finite sine mixture without changing its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Signed

open UniqueCFT.Report (Law)
open Recovery.Letter.Harmonic (trial bits estimate rule)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

private theorem product_mass (g : Signed I) (e : Tag.Gain) (t : ℝ) (x : I → ℝ) (a : I → Bool) :
    (Law.array (fun j => e.coin (t * g.vector x j))).mass (g.pull Bool.not a) =
      (Law.array (fun j => e.coin (t * x j))).mass a := by
  simp only [Law.array]
  rw [← Equiv.prod_comp g.perm (fun j => (e.coin (t * x j)).mass (a j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold vector pull twist
  cases g.flip i <;> simp [Tag.Gain.coin_flip]

theorem bit_mass (g : Signed (Fin 2)) (e : Tag.Gain) (t : ℝ)
    (x : Fin 2 → ℝ) (a : Tag.Bits) :
    (e.law t (g.vector x)).mass (g.pull Bool.not a) = (e.law t x).mass a :=
  product_mass g e t x a

theorem trial_mass (g : Signed I) (n : ℕ) (t : ℝ) (x : I → ℝ) (y : Fin n → I → Bool) :
    (trial n t (g.vector x)).mass (fun i => g.pull Bool.not (y i)) =
      (trial n t x).mass y := by
  simp only [trial,bits,Law.array]
  exact Finset.prod_congr rfl fun i _ => product_mass g Letter.Harmonic.gain t x (y i)

omit [Fintype I] [DecidableEq I] in
theorem estimate_pull (g : Signed I) {n : ℕ} (t : ℝ) (y : Fin n → I → Bool) :
    estimate t (fun i => g.pull Bool.not (y i)) = g.vector (estimate t y) := by
  funext i
  have he (a : I → Bool) : Tag.sign (g.pull Bool.not a i) = g.sign i * Tag.sign (a (g.perm i)) := by
    unfold pull twist sign
    cases g.flip i <;> cases a (g.perm i) <;> simp [Tag.sign]
  simp only [vector_apply,estimate,Layer.Match.Draw.sample,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem harmonic {g : Signed I} {R : (I → ℝ) → Law A} {v : Equiv.Perm A}
    (h : g.Compatible R v) (n : ℕ) (t : ℝ) :
    g.Compatible (Recovery.Letter.Harmonic.rule R n t) v := by
  intro x a
  have hn : Function.Involutive Bool.not := fun b => Bool.not_not b
  let e := Equiv.arrowCongr (Equiv.refl (Fin n)) (action Bool.not hn g).symm
  rw [rule,rule,Law.bind_mass,Law.mean,← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (trial n t (g.vector x)).mass (fun i => g.pull Bool.not (y i)) *
    (R (estimate t (fun i => g.pull Bool.not (y i)))).mass (v.symm a) =
      (trial n t x).mass y * (R (estimate t y)).mass a
  rw [trial_mass,estimate_pull,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Signed
end
