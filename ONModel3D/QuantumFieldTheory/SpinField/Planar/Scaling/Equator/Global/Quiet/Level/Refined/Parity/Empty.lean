module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Opposite
public import UniqueCFT.Entropy.WordPure
import Mathlib.Tactic.Linarith

/-! An empty region is approximable and commutes with itself.
Each of its approximating matrix factors has just one spectral ray.
The information against any partner therefore vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {P Q X Y B N : VonNeumannAlgebra H}

theorem scalar_entropy (hx : ‖x‖ = 1) (hf : Factor P) (hd : Apart P P) :
    factorEntropy x P = 0 := by
  obtain ⟨n,_,⟨e⟩⟩ := id hf
  obtain ⟨f,h⟩ := Chart.exists_diagonal_chart x e
  let R := f.spectrum
  have he (i j : Fin n) : i = j := by
    by_contra hij
    exact ((R.ray i).product (R.ray j) hf hd).ne (R.orth i j hij)
  have hw (i : Fin n) : R.weights x i = 1 := by
    have hv := R.sum_weights hx
    rw [Finset.sum_eq_single i (fun j _ hn => (hn (he j i)).elim) (by simp)] at hv
    exact hv
  rw [h.factor_eq,Spectrum.entropy]
  change -∑ i, R.weights x i * Real.log (R.weights x i) = 0
  simp [hw]

theorem empty_information (hx : ‖x‖ = 1) (hp : Approximable P) (hd : Apart P P)
    (hy : Apart P Y) (hf : FiniteInfo x P Y) : mutualInfo x P Y = 0 := by
  obtain ⟨S,hs⟩ := hp
  have ht := hf.tendsto_inner_left hx hy (hs.inner x)
  have he (n : ℕ) : mutualInfo x (S n) Y = 0 := by
    have hh := (hs.factor n).mutual_le_twice hx (hy.mono (hs.subset n) le_rfl)
    rw [scalar_entropy hx (hs.factor n) (hd.mono (hs.subset n) (hs.subset n)),mul_zero] at hh
    exact hh.antisymm (mutual_nonneg hx _ _)
  exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds (Eventually.of_forall he)

theorem ordinary (hx : ‖x‖ = 1) (a : Form.Triple P Y X)
    (hd : Apart P P) (hp : P ≤ Y) (hf : FiniteInfo x X Y) :
    (delta x P X Y).toReal = mutualInfo x X Y := by
  have he : join P Y = Y := le_antisymm (join_le.mpr ⟨hp,le_rfl⟩) (le_join_right ..)
  rw [direct hx a (he.symm ▸ hf),he,mutual_swap hx a.py.symm,
    empty_information hx a.base hd a.py ((hf.mono hx le_rfl hp).swap hx a.py.symm),sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity
