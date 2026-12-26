module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Expansion.Word

/-! Expand each overlap by its two orientations. The sums still run over
all choices when several of the sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
    (v : I → ℝ) (P N : List (Bool × I))

theorem insert_single_mul (i : I) {F : Sample I → ℝ} (hF : Continuous F) :
    insert g v P N (fun s => single i s * F s) =
      (∑ a : Bool, insert g v ((a,i)::P) ((!a,i)::N) F) / 2 := by
  rw [single_eq_word, Fintype.sum_bool]
  exact insert_word_mul g v P N [(true,i)] [(false,i)] hF

theorem insert_pair (i j : I) :
    insert g v P N (fun s => single i s * single j s) =
      (∑ a : Bool, ∑ b : Bool, physical g v ((a,i)::(b,j)::P) ((!a,i)::(!b,j)::N)) / 4 := by
  simp_rw [mul_comm (single i _)]
  rw [insert_single_mul g v P N j (continuous_single i)]
  simp only [insert_single, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring

theorem insert_triple (i j k : I) :
    insert g v P N (fun s => single i s * single j s * single k s) =
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        physical g v ((a,i)::(b,j)::(c,k)::P) ((!a,i)::(!b,j)::(!c,k)::N)) / 8 := by
  have hc : Continuous (fun s => single i s * single j s) :=
    (continuous_single i).mul (continuous_single j)
  simp_rw [mul_comm _ (single k _)]
  rw [insert_single_mul g v P N k hc]
  simp only [insert_pair, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
