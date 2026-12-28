module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Definition

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate

/-!
# Half-plane interpolation for a separated translation

The integer height has increment two for axial and diagonal steps.
The two available mirrors determine the initial integer time and
the analytic bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F G : Observable} {A B : Set Site} {n p : ℕ} {d : ℤ}

def moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (F G : Observable) (v : Site) : ℝ :=
  ∫ σ, shift v F σ * G σ ∂ν.toMeasure

/-- A positive sample index `j` represents a translation of `j-p` steps.
The original correlation therefore occurs at `p/n`. -/
theorem interpolate (hν : IsReflectionPositiveState ν.toMeasure) (N : Normal) (hn : 0 < n)
    (hA : A.Finite) (hB : B.Finite) (hAs : A ⊆ {x | d ≤ N.ht x})
    (hBs : B ⊆ {x | N.ht x ≤ d - 2 * p}) (hF : IsLocalL2 ν.toMeasure A F)
    (hG : IsLocalL2 ν.toMeasure B G) {M : ℝ}
    (hhigh : Transfer.reflect N ν.toMeasure d F F ≤ M)
    (hlow : Transfer.reflect N ν.toMeasure (d - 2*p) G G ≤ M) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P {z | 0 < z.re} ∧
      (∀ z : ℂ, 0 < z.re → ‖P z‖ ≤ M) ∧
      ∀ j : ℕ, 0 < j →
        P ((j : ℂ) / n) = (moment ν F G (((j : ℤ) - p) • N.v) : ℂ) := by
  have hr : N.mirror (d - p) '' B ⊆ {x | d ≤ N.ht x} := by
    rintro _ ⟨x,hx,rfl⟩
    change d ≤ N.ht (N.mirror (d - p) x)
    have h : N.ht x ≤ d - 2 * p := hBs hx
    rw [N.ht_mirror]
    omega
  obtain ⟨P,hP,hb,he⟩ := Transfer.mixed N hν hA (hB.image _) hAs hr hF
    (hG.pullback (N.mirror_preserving hν (d - p)))
  have hz (z : ℂ) (h : 0 < z.re) : 0 < ((n : ℂ) * z).re := by
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      using mul_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ)) h
  refine ⟨fun z => P ((n : ℂ) * z), ?_, ?_, ?_⟩
  · intro z h
    exact ((hP _ (hz z h)).comp z
      ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
  · intro z h
    have hm := hb _ (hz z h)
    change ‖P _‖ ≤ (Transfer.reflect N ν.toMeasure d F F + Transfer.reflect N ν.toMeasure d
      (N.reflect (d - p) G) (N.reflect (d - p) G)) / 2 at hm
    rw [Transfer.square N hν hG d p] at hm
    exact hm.trans (by linarith only [hhigh,hlow])
  · intro j hj
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp only
    rw [mul_div_cancel₀ _ hn', he j hj]
    exact congrArg Complex.ofReal (Transfer.shift N hν hF hG d p j)

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
