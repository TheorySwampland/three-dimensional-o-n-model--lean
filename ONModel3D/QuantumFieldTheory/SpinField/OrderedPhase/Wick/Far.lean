module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Separated
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ClusterLimit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.TransverseLower

/-! A single translated slot clusters against the remaining slots of
its block. Its mean vanishes, so the full moment and every pairing
term of the Wick remainder tend to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

theorem Realized.tendsto_block_update (h : Realized μ) (s : Finset (Fin n))
    {i : Fin n} (hi : i ∈ s) (f : Fin n → SpinTest N)
    (hf : ∀ j, HasCompactSupport (⇑(f j))) :
    Tendsto (fun u : Point 2 =>
      blockMoment μ s (Function.update f i (spatialShift (-u) (f i))))
      (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨_,_,_,he,hβ,hr,hR,hl⟩ := h
  have ht := spatial_cluster he hβ rfl hr hR hl (subword (s.erase i) f).test
    (fun _ : Fin 1 => f i) (fun _ => hf _) (fun _ => hf i)
  have hz : mixedMoment μ (fun _ : Fin 1 => f i) = 0 := by
    simpa only [mixedMoment,Fin.prod_univ_one] using integral_subseq_zero he.stationary rfl hl (f i)
  rw [hz,mul_zero] at ht
  refine ht.congr fun u => ?_
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,Fin.prod_univ_one]
  rw [← Finset.prod_erase_mul _ _ hi,Function.update_self]
  refine congrArg (· * _) ((subword_read (s.erase i) f ω).trans ?_)
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem Realized.tendsto_split_update (h : Realized μ) (s : Finset (Fin n))
    {i : Fin n} (hi : i ∈ s) (f : Fin n → SpinTest N)
    (hf : ∀ j, HasCompactSupport (⇑(f j))) :
    Tendsto (fun u : Point 2 =>
      h.data.splitMoment s (Function.update f i (spatialShift (-u) (f i))))
      (cocompact (Point 2)) (𝓝 0) := by
  have ht := (h.tendsto_block_update s hi f hf).mul_const (blockMoment μ sᶜ f)
  rw [zero_mul] at ht
  refine ht.congr fun u => ?_
  rw [h.data.splitMoment_apply]
  refine congrArg (_ * ·) (blockMoment_congr μ sᶜ fun j hj => ?_)
  exact (Function.update_of_ne (fun he : j = i => Finset.mem_compl.mp hj (he.symm ▸ hi)) _ _).symm

theorem Realized.tendsto_remainder (h : Realized μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) (hf : ∀ j, HasCompactSupport (⇑(f j))) :
    Tendsto (fun u : Point 2 => directional (h.data.remainder i) a
      (Function.update f i ((f i).compSubConstCLM ℝ u))) (cocompact (Point 2)) (𝓝 0) := by
  let g := readings a f
  have hg (j) : HasCompactSupport (⇑(g j)) := hasCompactSupport_directionTest _ (hf j)
  have he (u : Point 2) : readings a (Function.update f i ((f i).compSubConstCLM ℝ u)) =
      Function.update g i (spatialShift (-u) (g i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [readings,Function.update_self,Function.update_self]
      apply SchwartzMap.ext
      intro y
      rw [directionTest_apply,SchwartzMap.compSubConstCLM_apply,spatialShift_apply,
        ← sub_eq_add_neg]
      rfl
    · rw [readings,Function.update_of_ne hj,Function.update_of_ne hj]
      rfl
  have hu := h.tendsto_block_update Finset.univ (Finset.mem_univ i) g hg
  have hs := tendsto_finsetSum (Finset.univ.erase i) (fun j _ =>
    h.tendsto_split_update {i,j} (Finset.mem_insert_self i {j}) g hg)
  simpa only [directional_apply,he,h.data.remainder_apply,blockMoment_univ,
    Finset.sum_const_zero,sub_zero] using hu.sub hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
