module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Residual

/-! Erase an arbitrary fixed number of ordered bridges. At each probe order the mixed and time polynomials leave a bounded polynomial in the number of bridges, hence its vacuum value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

open LeeYang.Truncation
variable {ι : Type} {f : Filter ι} {U : Ultrafilter ι} {A : ι → Trial J}

def Preserved (A : ι → Trial J) (f : Filter ι) (S : Finset J) : Prop :=
  ∀ k, Tendsto (fun i => (A i).read S 1 - (A i).left k S) f (𝓝 0)

theorem Sequence.discard (h : Sequence A U) {S : Finset J} (hs : Preserved A U S)
    (k : ℕ) (T : Finset J) :
    Tendsto (fun i => (A i).remainder k T S) U (𝓝 0) := by
  obtain ⟨B,hB⟩ := h.time_bound k (T.card*2)
  obtain ⟨V,hV⟩ := h.vacuum_limit S
  have hp : Tendsto (fun i => (A i).power k) U (𝓝 1) := tendsto_pi_nhds.mp h.masses k
  have hl : Tendsto (fun i => (A i).left k S) U (𝓝 V) := by
    simpa only [sub_sub_cancel,sub_zero] using hV.sub (hs k)
  have he := hV.mul ((hp.mul hV).sub hl)
  rw [one_mul,sub_self,mul_zero] at he
  exact tiny_product hB he fun i => (A i).remainder_bound k T S

theorem Sequence.paid (h : Sequence A U) (S : Finset J)
    (hi : ∀ T, T ⊂ S → Preserved A U T) :
    ∃ P : ℕ → ℝ, InCount P ∧ ∀ k,
      Tendsto (fun i => (A i).joint k S 1 - (A i).left k S) U (𝓝 (P k)) := by
  choose D hd ht using h.moment_limit
  choose B hb using h.vacuum_limit
  let F (T : Finset J) (k : ℕ) := D T k * B (S \ T)
  refine ⟨fun k => ∑ T ∈ S.powerset.erase ∅, F T k,InCount.sum _ (u := F) ?_,fun k => ?_⟩
  · intro T _
    obtain ⟨p,hp⟩ := hd T
    exact ⟨p * Polynomial.C (B (S \ T)),fun k => by simp only [F,hp,Polynomial.eval_mul,
      Polynomial.eval_C]⟩
  let G (i : ι) (T : Finset J) := (A i).moment k T * (A i).read (S \ T) 1 -
    (A i).remainder k T (S \ T)
  have he (T : Finset J) (hT : T ∈ S.powerset.erase ∅) :
      Tendsto (fun i => G i T) U (𝓝 (F T k)) := by
    have hu := Finset.mem_erase.mp hT
    have hs : S \ T ⊂ S := by
      obtain ⟨j,hj⟩ := Finset.ne_empty_iff_nonempty.mp hu.1
      exact ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp
        (h (Finset.mem_powerset.mp hu.2 hj))).2 hj⟩
    simpa only [sub_zero] using ((ht T k).mul (hb (S \ T))).sub
      (h.discard (hi _ hs) k T)
  refine (tendsto_finsetSum _ he).congr fun i => ?_
  rw [(A i).formula S k,add_sub_cancel_left]

theorem Sequence.preserve (h : Sequence A U) (S : Finset J) : Preserved A U S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · intro k
      have hp : Tendsto (fun i => (A i).power k) U (𝓝 1) := tendsto_pi_nhds.mp h.masses k
      have he (i : ι) : (A i).read ∅ 1 = 1 := by
        let : Nonempty ↥(A i).box := ⟨⟨0,(A i).inside⟩⟩
        exact background_empty ..
      simp_rw [he,Trial.left_empty]
      simpa only [sub_self] using hp.const_sub 1
    obtain ⟨L,hL,C,hC⟩ := h.left_limit S
    obtain ⟨P,hP,ht⟩ := h.paid S ih
    have hu : Tendsto (fun i k => (A i).joint k S 1) U (𝓝 (fun k => L k + P k)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      simpa only [add_sub_cancel] using (hL k).add (ht k)
    have hy : InCount (fun k => L k + P k) := by
      apply polynomial_limit (k := S.card) h.masses hu
      refine .of_forall fun i => ?_
      let : Nonempty ↥(A i).box := ⟨⟨0,(A i).inside⟩⟩
      exact mixed_bound _ (A i).ordinary (A i).double hs zero_le_one
    have hm : InCount L := by simpa only [add_sub_cancel_right] using hy.sub hP
    intro k
    have h0 := (hL 0).sub (hL k)
    rw [hm.constant hC k,sub_self] at h0
    exact h0.congr fun i => by rw [Trial.left_zero]

theorem Sequence.erase (h : Sequence A f) (S : Finset J) : Preserved A f S := by
  intro k
  exact (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => (h.mono hU).preserve S k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
