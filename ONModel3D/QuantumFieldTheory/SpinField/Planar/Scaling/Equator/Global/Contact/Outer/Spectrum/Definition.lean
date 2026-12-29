module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Moment
public import UniqueCFT.Entropy.SSA.Spectrum

/-! # Spectral mass at small eigenvalues of the conditional reduction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum

open MeasureTheory Matrix Real
open UniqueCFT.Entropy
open Plane (block data sample)
open Prior.Amplitude.Schmidt (Nuclear pair dot_inner tail_le)

def loss {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℝ) (h : ρ.PosSemidef)
    (L : ℝ) : ℝ :=
  ∑ i, if (SSA.Resolution.spectral h).val i < exp (-L) then (SSA.Resolution.spectral h).val i else 0

def average (n k : ℕ) (Z A B : Finset Sweep.Site) (L : ℝ) : ℝ :=
  ∑ z : UniqueCFT.Entropy.Pattern (block k Z), UniqueCFT.Entropy.weight (data (sample n)) z *
    loss (reduction (PinnedLaw (data (sample n)) z) (block k A) (block k B))
      (reduction_posSemidef _ _ _) L

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {G F : Matrix ι κ ℝ}

theorem loss_le {V L : ℝ} (hV : 4*V ≤ L) (hn : Nuclear F (exp V)) :
    loss (G * Gᴴ) (posSemidef_self_mul_conjTranspose G) L ≤
      pair (G-F) (G-F) + 2 * exp (-V) := by
  let hh := (posSemidef_self_mul_conjTranspose G).isHermitian
  let l := hh.eigenvalues
  let v (i : ι) := (hh.eigenvectorBasis i).ofLp
  have hv (i j) : v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have h := orthonormal_iff_ite.mp hh.eigenvectorBasis.orthonormal i j
    rw [dot_inner] at h
    exact h
  have hw (i j) : (v i ᵥ* G) ⬝ᵥ (v j ᵥ* G) = if i = j then l i else 0 := by
    have he : (G * Gᴴ) *ᵥ v j = l j • v j := hh.mulVec_eigenvectorBasis j
    rw [Prior.Amplitude.Schmidt.gram, he, dotProduct_smul, hv, smul_eq_mul]
    split_ifs with h
    · rw [h,mul_one]
    exact mul_zero _
  change (∑ i, if l i < exp (-L) then l i else 0) ≤ _
  rw [← Finset.sum_filter]
  refine (tail_le (s := exp (-(2*V))) (fun i _ j _ => hv i j)
    (fun i _ j _ => hw i j) (fun i hi => ?_) (exp_pos _) hn).trans_eq ?_
  · refine (Finset.mem_filter.mp hi).2.le.trans ?_
    rw [← exp_natCast_mul]
    apply exp_le_exp.mpr
    push_cast
    linarith only [hV]
  rw [← exp_add, show -(2*V)+V = -V by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum
end
