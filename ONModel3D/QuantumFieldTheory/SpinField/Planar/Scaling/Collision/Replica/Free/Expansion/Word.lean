module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Expansion.Basic

/-! Assign each occurrence of an external leg independently to one
of the two copies. For a real insertion the two orientations have the
same coefficient, even if several sites agree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open MeasureTheory
open Probe (single continuous_single assign)
open scoped ComplexConjugate

variable (ν : State) (v : Dose)

section Insert

variable (P N : Legs)

theorem insert_word_mul (A B : Legs) {F : Sample Site → ℝ} (hF : Continuous F) :
    insert ν v P N (fun s => word (spin s) A B * F s) =
      (insert ν v (A ++ P) (B ++ N) F + insert ν v (B ++ P) (A ++ N) F) / 2 := by
  let H (A B : Legs) (s : Sample Site) := word (spin s) A B * tilt v s * F s
  have hi (A B : Legs) : Integrable (fun z => H A B (angles z)) (ν.toMeasure.prod ν.toMeasure) :=
    ((((continuous_word continuous_spin A B).mul (continuous_tilt v)).mul hF).comp
      continuous_angles).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (s : Sample Site) : word (spin s) P N * tilt v s * (word (spin s) A B * F s) =
      (H (A ++ P) (B ++ N) s + H (B ++ P) (A ++ N) s) / 2 := by
    rw [mul_mul_mul_comm,Probe.word_mul]
    unfold H
    ring
  simp only [insert,mean,he,integral_div,integral_add (hi _ _) (hi _ _)]
  rfl

theorem insert_word (A B : Legs) :
    insert ν v P N (fun s => word (spin s) A B) =
      (physical ν v (A ++ P) (B ++ N) + physical ν v (B ++ P) (A ++ N)) / 2 := by
  simpa only [Pi.one_apply,mul_one,insert_one] using
    insert_word_mul ν v P N A B (F := 1) continuous_const

theorem insert_single (i : Site) : insert ν v P N (single i) =
    (physical ν v ((true,i)::P) ((false,i)::N) +
      physical ν v ((false,i)::P) ((true,i)::N)) / 2 := by
  rw [Probe.single_eq_word,insert_word]
  rfl

theorem insert_single_mul (i : Site) {F : Sample Site → ℝ} (hF : Continuous F) :
    insert ν v P N (fun s => single i s * F s) =
      (∑ a : Bool, insert ν v ((a,i)::P) ((!a,i)::N) F) / 2 := by
  rw [Probe.single_eq_word,Fintype.sum_bool]
  exact insert_word_mul ν v P N [(true,i)] [(false,i)] hF

theorem insert_pair (i j : Site) :
    insert ν v P N (fun s => single i s * single j s) =
      (∑ a : Bool, ∑ b : Bool, physical ν v ((a,i)::(b,j)::P) ((!a,i)::(!b,j)::N)) / 4 := by
  simp_rw [mul_comm (single i _)]
  rw [insert_single_mul ν v P N j (continuous_single i)]
  simp only [insert_single,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  ring

theorem insert_triple (i j k : Site) :
    insert ν v P N (triple i j k) =
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        physical ν v ((a,i)::(b,j)::(c,k)::P) ((!a,i)::(!b,j)::(!c,k)::N)) / 8 := by
  have hc : Continuous (fun s => single i s * single j s) :=
    (continuous_single i).mul (continuous_single j)
  unfold triple
  simp_rw [mul_comm _ (single k _)]
  rw [insert_single_mul ν v P N k hc]
  simp only [insert_pair,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  ring

end Insert

variable (p n : List Site)

theorem prefix_eq (A : Legs) {F : Sample Site → ℝ} (hF : Continuous F) :
    mean ν (fun s =>
      ((A.map (spin s)).prod * ((p.map (Prod.mk true)).map (folded s)).prod *
        conj ((n.map (Prod.mk true)).map (folded s)).prod).re * tilt v s * F s) =
      ∑ σ, ∑ τ, insert ν v (A ++ assign p σ) (assign n τ) F := by
  let H (σ : Fin p.length → Bool) (τ : Fin n.length → Bool) (s : Sample Site) :=
    word (spin s) (A ++ assign p σ) (assign n τ) * tilt v s * F s
  have hc (σ τ) : Continuous (H σ τ) :=
    ((continuous_word continuous_spin _ _).mul (continuous_tilt v)).mul hF
  simp only [Probe.word_assign,Finset.sum_mul,insert]
  rw [mean_finsetSum ν Finset.univ (fun σ s => ∑ τ, H σ τ s)
    (fun σ _ => continuous_finsetSum _ fun τ _ => hc σ τ)]
  exact Finset.sum_congr rfl fun σ _ => mean_finsetSum ν Finset.univ (H σ) fun τ _ => hc σ τ

theorem block_eq {F : Sample Site → ℝ} (hF : Continuous F) :
    block ν v p n F = ∑ σ, ∑ τ, insert ν v (assign p σ) (assign n τ) F := by
  simpa only [List.map_nil,List.prod_nil,one_mul,List.nil_append,block,word] using
    prefix_eq ν v p n [] hF

theorem observed_eq :
    observed ν v (p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ σ, ∑ τ, physical ν v (assign p σ) (assign n τ) := by
  simpa only [block_one,insert_one] using block_eq ν v p n (F := 1) continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
