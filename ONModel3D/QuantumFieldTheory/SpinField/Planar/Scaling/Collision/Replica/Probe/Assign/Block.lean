module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Assign.Basic

/-! Expand the folded word with a fixed list of already assigned
positive legs. The insertion may depend continuously on both sheets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge
open scoped ComplexConjugate

variable {I E : Type}

theorem word_assign (s : Sample I) (p n : List I) (A : List (Bool × I)) :
    ((A.map (spin s)).prod * ((p.map (Prod.mk true)).map (folded s)).prod *
      conj ((n.map (Prod.mk true)).map (folded s)).prod).re =
      ∑ σ, ∑ τ, word (spin s) (A ++ assign p σ) (assign n τ) := by
  rw [prod_assign, Finset.mul_sum, Finset.sum_mul]
  simp only [prod_assign, map_sum, Finset.mul_sum, Complex.re_sum, word,
    List.map_append, List.prod_append]

variable [Fintype I] [Fintype E] (g : Graph I E)

theorem mean_sum {J K : Type} [Fintype J] [Fintype K] (F : J → K → Sample I → ℝ)
    (hc : ∀ j k, Continuous (F j k)) :
    mean g (fun s => ∑ j, ∑ k, F j k s) = ∑ j, ∑ k, mean g (F j k) := by
  rw [mean_finsetSum g Finset.univ (fun j s => ∑ k, F j k s)
    (fun j _ => continuous_finsetSum _ fun k _ => hc j k)]
  exact Finset.sum_congr rfl fun j _ => mean_finsetSum g Finset.univ (F j) fun k _ => hc j k

variable (v : I → ℝ) (p n : List I)

theorem prefix_eq (A : List (Bool × I)) {F : Sample I → ℝ} (hc : Continuous F) :
    mean g (fun s =>
      ((A.map (spin s)).prod * ((p.map (Prod.mk true)).map (folded s)).prod *
        conj ((n.map (Prod.mk true)).map (folded s)).prod).re * tilt v s * F s) =
      ∑ σ, ∑ τ, insert g v (A ++ assign p σ) (assign n τ) F := by
  simp only [word_assign, Finset.sum_mul, insert]
  exact mean_sum g (fun σ τ s =>
    word (spin s) (A ++ assign p σ) (assign n τ) * tilt v s * F s)
    fun _ _ => ((continuous_word continuous_spin _ _).mul (continuous_tilt v)).mul hc

theorem block_eq {F : Sample I → ℝ} (hc : Continuous F) :
    Response.block g v p n F = ∑ σ, ∑ τ, insert g v (assign p σ) (assign n τ) F := by
  simpa only [List.map_nil, List.prod_nil, one_mul, List.nil_append, Response.block, word]
    using prefix_eq g v p n [] hc

theorem observed_eq :
    observed g v (p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ σ, ∑ τ, physical g v (assign p σ) (assign n τ) := by
  simpa only [Response.block_one, insert_one] using block_eq g v p n (F := 1) continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
