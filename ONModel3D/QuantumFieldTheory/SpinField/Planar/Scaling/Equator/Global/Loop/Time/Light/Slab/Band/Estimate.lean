module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Placement

/-! # The physical bound from unit matrix tests at a fixed aspect ratio -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open Word (incidentSites)
open scoped Topology Matrix.Norms.L2Operator


open Light.Plane (Whole step)
open Frequency
open Chess (small signal price)

variable {s t : Finset Bit} {ν : ProbabilityMeasure Config}

def Facing (j : Fin 2) (L R : ℕ) (a : Sweep.Site) (s t : Finset Bit) : Prop :=
  Placement j L R a s t ∨ Placement j L R a t s

/-- The angular experiment occupies a cube of side 8L. Each of its
eight reflected cells carries its own signed displacement. -/
def LocalBound (L R m : ℕ) : Prop :=
  ∀ (j : Fin 2) (a : Sweep.Site) {s t : Finset Bit}, Facing j L R a s t →
    ∀ (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ),
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ∀ odd : Bool,
        ∀ᶠ n in atTop,
          ‖(small (signal odd m (Word.pair (4*L-1) (4*L-1) L n a X Y))).trace‖ ≤
            Real.exp (price (4*L-1) (4*L-1) (4*L-1) - 16*m)

/-- Fix an aspect ratio before the step size. Arbitrary fixed positive
lower bounds on m/R suffice for absorbing the pressure remainder. -/
def Estimate : Prop :=
  ∀ H : ℕ, 0 < H → ∃ J : ℕ, 0 < J ∧ ∀ D : ℕ, 0 < D →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ m : ℕ, J*m ≤ R.val → R.val ≤ D*m →
      LocalBound (64*H*R.val) R.val m

private theorem unit {K : ℝ} (hK : 0 < K) (X : Matrix (Row s) (Row s) ℂ) (hX : ‖X‖ ≤ K) :
    ∃ A : Matrix (Row s) (Row s) ℂ, ‖A‖ ≤ 1 ∧ (K:ℂ) • A = X := by
  refine ⟨(K:ℂ)⁻¹ • X,?_,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hK.ne') X⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hK.le,inv_mul_le_iff₀ hK,mul_one]
  exact hX

private theorem scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A X Y : E →L[ℂ] E) (c : ℂ) (odd : Bool) (m l : ℕ) :
    displaced A (c • X) (c • Y) odd m l = (c*c) • displaced A X Y odd m l := by
  rw [displaced_sum,displaced_sum,smul_sub,Finset.smul_sum,Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_comm,mul_assoc]

theorem LocalBound.displaced_le {L R m : ℕ} (h : LocalBound L R m)
    (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hm : 0 < m) (hL : 100*m < L)
    {l : ℕ} (hl : L+1 ≤ l) {j : Fin 2} {a : Sweep.Site} (hp : Facing j L R a s t)
    {K : ℝ} (hK : 0 < K) (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ)
    (hX : ‖X‖ ≤ K) (hY : ‖Y‖ ≤ K) (odd : Bool) :
    ‖displaced (step hν) (Edge.digit hν s X) (Edge.digit hν t Y) odd m l‖ ≤
      K * K * Real.exp (-(m:ℝ)) := by
  obtain ⟨A,hA,rfl⟩ := unit hK X hX
  obtain ⟨B,hB,rfl⟩ := unit hK Y hY
  rw [Edge.digit_smul,Edge.digit_smul,scale,norm_smul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hK.le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg K)
  have hf := h j a hp A B hA hB odd
  have h₀ : 0 < L := by omega
  rcases hp with hp | hp
  · exact Word.of_small hν _ _ a (hp.inside h₀ Finset.subset_union_left)
      (hp.inside h₀ Finset.subset_union_right) (hp.disjoint hR) A B odd m L l hm hL hl hf
  · exact Word.of_small hν _ _ a (hp.inside h₀ Finset.subset_union_right)
      (hp.inside h₀ Finset.subset_union_left) (hp.disjoint hR).symm A B odd m L l hm hL hl hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
