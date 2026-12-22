module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum

/-! A limit of normalized Wick sums requires convergence only off the diagonal. Each retained slot contributes its own field normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter Finset Pairing
open scoped Topology

theorem contraction {ι : Type} [LinearOrder ι] {c : ℝ} {C : ℕ → ι → ι → ℝ}
    {D : ι → ι → ℝ}
    (h : ∀ i j, i ≠ j → Tendsto (fun a => c^2 * C a i j) atTop (𝓝 (D i j))) (s : Finset ι) :
    Tendsto (fun a => c^s.card * pairSum (C a) s) atTop (𝓝 (pairSum D s)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hs
    · simp only [h0,card_empty,pow_zero,one_mul,pairSum_empty]
      exact tendsto_const_nhds
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    simp only [pairSum_step _ hi s.min'_le,Finset.mul_sum]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hij := (ne_of_mem_erase hj).symm
    have hc : s.card = 2 + ((s.erase i).erase j).card := by
      have := card_erase_add_one hi
      have := card_erase_add_one hj
      omega
    refine ((h _ _ hij).mul (ih _ (erase_pair_ssubset hi j))).congr fun a => ?_
    rw [hc,pow_add]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
