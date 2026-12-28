module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Volume

/-! Reflect a local angular character against the positive field on the identified block. The pin estimate is used once and does not depend on the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Dipole Bridge.Arm
open Ring.Lattice.Certificate renaming phase → spinPhase
open Ring.Lattice.Certificate (continuous_phase echo reflect)
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Exterior (pin mass fieldWord Side field_local continuous_pin field_echo mass_pos)
open scoped ComplexConjugate

namespace Word

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B : Finset Site}
    {n : Normal} {k : ℤ} {C β t : ℝ} {R : ℕ} {p : XY.Charge Site}

def signal (p : XY.Charge Site) (σ : SpinConfiguration 2) : ℂ := p (spinPhase σ)

theorem continuous_signal (p : XY.Charge Site) : Continuous (signal p) :=
  continuous_subtypeVal.comp ((map_continuous p).comp continuous_phase)

theorem read_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Finset Site)
    (p : XY.Charge Site) (t : ℝ) :
    reading ν B p t = realPair ν (signal p) (fieldWord B t) / mass ν B t := by
  simp only [reading,realPair,signal,fieldWord,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,test,XY.re]

theorem reflected (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : Ring.Lattice.Certificate.Local A (signal p)) (hs : Side n k A B) (t : ℝ) :
    realPair ν (signal p) (fieldWord B t) ^ 2 ≤
      echo ν n k (signal p) * echo ν n k (fieldWord B t) := by
  have hc : Continuous (fieldWord B t) := Complex.continuous_ofReal.comp (continuous_pin B t)
  rcases hs with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact Reflection.complex_sq_le hr n (le_refl k)
      A.finite_toSet (fun x hx => hs x hx) B.finite_toSet (fun x hx => ht x hx)
      (continuous_signal _) hl hc (field_local B t)
  · rw [realPair_comm,mul_comm]
    exact Reflection.complex_sq_le hr n (le_refl k)
      B.finite_toSet (fun x hx => ht x hx) A.finite_toSet (fun x hx => hs x hx)
      hc (field_local B t) (continuous_signal _) hl

theorem field_bound (hp : ExteriorPin C) (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 0 ≤ t)
    (hR : 1 ≤ R) (c : Site) (hl : Ring.Lattice.Certificate.Local A (signal p))
    (hs : Side n k A B) (hB : ∀ y ∈ B, ‖y - c‖ ≤ 2 * (R:ℝ))
    (ho : ∀ y ∈ B, 10 * (R:ℝ) ≤ ‖n.mirror k y - c‖) :
    reading (XY.freeState β) B p t ^ 2 ≤ C * echo (XY.freeState β) n k (signal p) := by
  have hr := (free_regular hβ).reflection
  have h₁ := Exterior.joint_bound hp hβ.1.le hβ.2 ht hR c B (B.image (n.mirror k)) hB
    fun y hy => by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
      exact ho u hu
  rw [Exterior.mass_image hr,← sq,← field_echo] at h₁
  have h₂ : 0 ≤ echo (XY.freeState β) n k (signal p) := by
    refine Reflection.complex_nonneg hr n A.finite_toSet ?_ (continuous_signal _) hl
    rcases hs with hs|hs
    · exact .inl fun x hx => hs.1 x hx
    · exact .inr fun x hx => hs.1 x hx
  rw [read_pair,div_pow,div_le_iff₀ (pow_pos (mass_pos ..) _)]
  exact (reflected hr hl hs t).trans
    ((mul_le_mul_of_nonneg_left h₁ h₂).trans_eq (by ring))

theorem hard_bound (hp : ExteriorPin C) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hR : 1 ≤ R) (c : Site) {Λ : Finset Site} (T : Finset ↥Λ)
    {r : XY.Charge ↥Λ} (hr : Neutral r)
    (hl : Ring.Lattice.Certificate.Local A (signal (relabel Subtype.val r)))
    (hs : Side n k A (T.image Subtype.val))
    (hB : ∀ y ∈ T.image Subtype.val, ‖y - c‖ ≤ 2 * (R:ℝ))
    (ho : ∀ y ∈ T.image Subtype.val, 10 * (R:ℝ) ≤ ‖n.mirror k y - c‖) :
    hard (Bridge.freeGraph hβ.1.le Λ) T r ^ 2 ≤
      C * echo (XY.freeState β) n k (signal (relabel Subtype.val r)) := by
  have he : 0 ≤ hard (Bridge.freeGraph hβ.1.le Λ) T r :=
    XY.fourier_nonneg _ (Bridge.freeGraph hβ.1.le Λ).nonneg _
  have h₀ := (sq_nonneg _).trans (field_bound hp hβ le_rfl hR c hl hs hB ho)
  refine (Real.le_sqrt he h₀).mp ?_
  refine hard_le hβ.1.le T hr fun t ht => ?_
  exact Real.le_sqrt_of_sq_le (field_bound hp hβ ht hR c hl hs hB ho)

theorem echo_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal)
    (k : ℤ) (p : XY.Charge Site) :
    echo ν n k (signal p) = corr ν (p / relabel (n.mirror k) p) := by
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  let a := p (spinPhase σ)
  let b := p (spinPhase σ ∘ n.mirror k)
  change ((a : ℂ) * conj (b : ℂ)).re = ((↑(a/b) : ℂ)).re
  rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,div_eq_mul_inv]

end Word
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
