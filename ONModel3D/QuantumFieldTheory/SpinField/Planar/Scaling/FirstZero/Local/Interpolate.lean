module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-! Choose the same positive interpolation nodes for every marked
window. The highest coefficient is a fixed linear combination of
readings at those nodes, even when the degree drops. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Filter Polynomial
open scoped Topology

theorem top_limit {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℂ} {g : ι → ℂ} {n : ℕ}
    (hp : ∀ i, TopTerm (F i) n (g i))
    (ht : ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (fun i => F i t) L (𝓝 0)) :
    Tendsto g L (𝓝 0) := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨s,hs,hn⟩ := (Set.Ioo_infinite hδ).exists_subset_card_eq (n+1)
  have hv : Set.InjOn (fun t : ℝ => (t : ℂ)) s := Complex.ofReal_injective.injOn
  let d (t : ℝ) := ∏ u ∈ s.erase t, ((t : ℂ) - (u : ℂ))
  have hl (t : ℝ) (hts : t ∈ s) : Tendsto (fun i => F i t / d t) L (𝓝 0) := by
    have h : Tendsto (fun i => F i t) L (𝓝 0) := hd (hs hts)
    simpa only [zero_div] using h.div_const (d t)
  have hsum := tendsto_finsetSum s hl
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun i => ?_
  obtain ⟨p,hdeg,hc,he⟩ := hp i
  have hlt : p.natDegree < s.card := hn.symm ▸ Nat.lt_succ_of_le hdeg
  have h := Lagrange.coeff_eq_sum hv (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt))
  rw [hn,Nat.add_sub_cancel,hc] at h
  simp only [he] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
