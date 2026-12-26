module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Degree.Polynomial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! Each occurrence of a moving window contributes at most one power
of the real parameter. The coefficient at the full count replaces
every moving window by its increment and leaves fixed marks in place. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision
open List (replicate)

private theorem repeat_top (M : ℝ → List RealTest → ℂ) (D : List RealTest → ℂ)
    (a b : RealTest) {n : ℕ} (h : ∀ P, TopTerm (fun t => M t P) n (D P))
    (hl : ∀ (t : ℝ) P Q, M t (P ++ (a + t • b) :: Q) =
      M t (P ++ a :: Q) + (t : ℂ) * M t (P ++ b :: Q))
    (k : ℕ) (P : List RealTest) :
    TopTerm (fun t => M t (replicate k (a + t • b) ++ P)) (k+n) (D (replicate k b ++ P)) := by
  induction k generalizing P with
  | zero => simpa using h P
  | succ k ih =>
    simp only [List.replicate_succ' (n := k),List.append_assoc,List.singleton_append,hl,Nat.succ_add]
    exact (ih (a :: P)).step (ih (b :: P))

variable {μ : FieldLaw 2}

private theorem word_top (hm : RegularLaw μ) (A B : Source) (j k : ℕ) (P : List RealTest) :
    TopTerm (fun t => moment μ (replicate j (A 0 + t • B 0) ++ P)
      (replicate k (A 1 + t • B 1))) (j+k)
      (moment μ (replicate j (B 0) ++ P) (replicate k (B 1))) := by
  have hn (Q : List RealTest) :
      TopTerm (fun t => moment μ Q (replicate k (A 1 + t • B 1))) k (moment μ Q (replicate k (B 1))) := by
    have hl (t : ℝ) (R N : List RealTest) : moment μ Q (R ++ (A 1 + t • B 1) :: N) =
        moment μ Q (R ++ A 1 :: N) + (t : ℂ) * moment μ Q (R ++ B 1 :: N) := by
      simp only [moment_perm_right μ List.perm_middle,moment_add_right hm.products,moment_smul_right]
    simpa only [List.append_nil,Nat.add_zero] using
      repeat_top (fun _ => moment μ Q) (moment μ Q) (A 1) (B 1)
        (fun _ => TopTerm.constant _) hl k []
  refine repeat_top (fun t Q => moment μ Q (replicate k (A 1 + t • B 1)))
    (fun Q => moment μ Q (replicate k (B 1))) (A 0) (B 0) hn ?_ j P
  intro t R N
  simp only [moment_perm_left μ List.perm_middle,moment_add_left hm.products,moment_smul_left]

theorem coefficient_top (hm : RegularLaw μ) (A B : Source) (n : ℕ) :
    TopTerm (fun t => coefficient μ (A + t • B) n) (2*n) (coefficient μ B n) := by
  simpa only [coefficient,Pi.add_apply,Pi.smul_apply,two_mul,List.append_nil] using
    (word_top hm A B n n []).div_const ((n.factorial : ℂ) ^ 2)

theorem marked_top (hm : RegularLaw μ) (A B : Source) (n : ℕ) (f : RealTest) :
    TopTerm (fun t => Pencil.coeff μ (A + t • B) f n 1) (2*n+1) (Pencil.coeff μ B f n 1) := by
  simp only [Pencil.coeff,Pencil.word,Pi.add_apply,Pi.smul_apply,two_mul,Nat.add_assoc]
  exact (word_top hm A B n (n+1) (replicate 1 f)).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
