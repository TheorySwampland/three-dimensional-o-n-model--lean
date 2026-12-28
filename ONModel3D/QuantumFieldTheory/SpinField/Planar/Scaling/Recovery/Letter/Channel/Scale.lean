module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Mark

/-! The two local experiments may use unrelated alphabets and
densities. Common positive rescaling is harmless for both
conditional laws, including the laws with revealed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Posterior Block
open StatisticalMechanics.FixedCenter.Five
local notation "Ω" => SpinConfiguration 2

variable {I J K : Type} {L : ℕ} {S : I × Fin 2 → Observable}
    {T : J × Fin 2 → Observable} {a : ℝ}

def entry (a : ℝ) (S : I × Fin 2 → Observable) (y : I × Fin 2 → ℝ)
    (k : Option (I ⊕ J)) (b : Fin 2) : Observable :=
  match k with
  | none => fun _ => Real.sqrt (-Real.log a)
  | some (.inl i) => fun σ => y (i,b) - S (i,b) σ
  | some (.inr _) => 0

def lift (e : K ≃ Option (I ⊕ J)) (a : ℝ) (S : I × Fin 2 → Observable)
    (y : I × Fin 2 → ℝ) (k : K × Fin 2) : Observable := entry a S y (e k.1) k.2

theorem measurable_lift (e : K ≃ Option (I ⊕ J)) (a : ℝ)
    (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ) (k : K × Fin 2) :
    Measurable (lift e a S y k) := by
  unfold lift entry
  split
  · exact measurable_const
  · exact measurable_const.sub (hS _)
  exact measurable_const

theorem local_lift (e : K ≃ Option (I ⊕ J)) (a : ℝ)
    (hs : ∀ i, Local L (S i)) (y : I × Fin 2 → ℝ) (k : K × Fin 2) :
    Local L (lift e a S y k) := by
  unfold lift entry
  split
  · exact ⟨∅,fun _ _ _ => rfl,fun _ h => False.elim h⟩
  · rename_i i _
    obtain ⟨D,hd,hD⟩ := hs (i,k.2)
    exact ⟨D,fun _ _ h => congrArg (_ - ·) (hd h),hD⟩
  exact ⟨∅,fun _ _ _ => rfl,fun _ h => False.elim h⟩

variable [Fintype I] [Fintype J]

theorem likelihood_lift [Fintype K] (e : K ≃ Option (I ⊕ J)) (ha : 0 < a) (ha' : a ≤ 1)
    (S : I × Fin 2 → Observable) (y : I × Fin 2 → ℝ) (σ : Ω) :
    likelihood (lift e a S y) 0 σ = a * likelihood S y σ := by
  have h := Real.log_nonpos ha.le ha'
  rw [likelihood,Fintype.sum_prod_type]
  simp only [lift,Pi.zero_apply,zero_sub,neg_sq]
  rw [e.sum_comp (fun p => ∑ b, entry a S y p b σ ^ 2),
    Fintype.sum_option,Fintype.sum_sum_type,likelihood,Fintype.sum_prod_type]
  have he : (∑ b, entry (J := J) a S y none b σ ^ 2) = -Real.log a + -Real.log a := by
    simp only [entry,Fin.sum_univ_two,Real.sq_sqrt (neg_nonneg.mpr h)]
  rw [he,← Real.exp_log ha,← Real.exp_add]
  simp only [entry,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,add_zero,Real.log_exp]
  congr 1
  ring

theorem mark_eq (c : Site) (L : ℕ) (v : Site) (hS : ∀ i, Measurable (S i))
    (hT : ∀ i, Measurable (T i)) (y : I × Fin 2 → ℝ) (z : J × Fin 2 → ℝ)
    (ha : 0 < a) (he : ∀ σ, likelihood S y σ = a * likelihood T z σ) :
    mark c L S hS y v = mark c L T hT z v := by
  have hr (ν : ProbabilityMeasure Ω) :
      Heat.post ν.toMeasure (table S) 1 y = Heat.post ν.toMeasure (table T) 1 z := by
    have := Heat.probability_post ν.toMeasure (measurable_table hS) one_pos y
    have := Heat.probability_post ν.toMeasure (measurable_table hT) one_pos z
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [← posterior_eq_integral ν hS,← posterior_eq_integral ν hT]
    simp only [posterior,he,mul_left_comm (F _) a,integral_const_mul,
      mul_div_mul_left _ _ ha.ne']
  funext σ
  unfold mark
  refine congrArg (fun t => min (1 : ℝ) (t / 2)) (Finset.sum_congr rfl fun J _ => ?_)
  simp only [localGap,pinned,Block.reference,conditioned,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel
end
