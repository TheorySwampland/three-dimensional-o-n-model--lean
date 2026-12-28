module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Limit

/-!
# Derivatives of the limiting kernel

At small widths the kernel is smooth near separated positions. Uniform
convergence of every derivative makes the limit smooth and identifies
its derivatives with the limits already obtained.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B a : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]
    {v : C → Point 2} {x : C ⊕ S → Point 2}

omit [Fintype C] [Fintype S] [DecidableEq C] in
/-- Small pairs around separated centers have distinct ends. -/
theorem ends_injective (hv : ∀ c, radius (v c) = 1) {w : C → ℝ}
    (hw : ∀ c, 0 < w c ∧ w c < a) (hx : Apart (4*a) x) (ha : 0 < a) :
    Injective (ends v w x) := by
  have hs (c : C) (b : Bool) : radius ((sign b * w c) • v c) = w c := by
    rw [radius_line _ (hv c), abs_mul, sign_abs, one_mul, abs_of_pos (hw c).1]
  have hfar {k m : C ⊕ S} (hkm : k ≠ m) {p r : Point 2} (hp : radius p ≤ a) (hr : radius r ≤ a) :
      x k + p ≠ x m + r := by
    intro he
    have h₁ := radius_triangle r (-p)
    rw [radius_neg, ← sub_eq_add_neg, show r - p = x k - x m by
      rw [sub_eq_sub_iff_add_eq_add, add_comm r, ← he, add_comm]] at h₁
    linarith [hx k m hkm]
  have h₀ : radius (0 : Point 2) ≤ a := by
    simp only [radius, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
    exact ha.le
  rintro (⟨c, b⟩ | s) (⟨d, e⟩ | r) he
  · by_cases hcd : c = d
    · subst hcd
      have h₁ : (sign b * w c) • v c = (sign e * w c) • v c := add_left_cancel he
      have hbe : b = e := by
        by_contra hne
        have h₂ : ((sign b - sign e) * w c) • v c = 0 := by
          rw [sub_mul, sub_smul, h₁, sub_self]
        have h₃ := radius_line ((sign b - sign e) * w c) (hv c)
        rw [h₂] at h₃
        have hn : |sign b - sign e| = 2 := by
          cases b <;> cases e <;> simp_all [sign] <;> norm_num
        rw [abs_mul, hn, abs_of_pos (hw c).1] at h₃
        simp only [radius, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero, Real.sqrt_zero] at h₃
        linarith [(hw c).1]
      rw [hbe]
    · exact absurd he (hfar (fun h => hcd (Sum.inl_injective h))
        ((hs c b).trans_le (hw c).2.le) ((hs d e).trans_le (hw d).2.le))
  · refine absurd (he.trans (add_zero _).symm) (hfar Sum.inl_ne_inr
      ((hs c b).trans_le (hw c).2.le) h₀)
  · refine absurd ((add_zero _).trans he) (hfar Sum.inr_ne_inl h₀
      ((hs d e).trans_le (hw d).2.le))
  · have h₁ : x (Sum.inr s) = x (Sum.inr r) := he
    by_contra hne
    have h₂ := hx (Sum.inr s) (Sum.inr r) fun h => hne (by rw [Sum.inr_injective h])
    rw [h₁, sub_self] at h₂
    linarith

omit [DecidableEq C] in
theorem open_injective : IsOpen {x : C ⊕ S → Point 2 | Injective x} := by
  have hc : Continuous fun (y : C ⊕ S → Point 2) (i : Fin (Fintype.card (C ⊕ S))) =>
    y ((Fintype.equivFin (C ⊕ S)).symm i) := by fun_prop
  convert (Fixed.Construction.isOpen_injective_config (Fintype.card (C ⊕ S))).preimage hc using 1
  ext y
  exact (Equiv.injective_comp (Fintype.equivFin (C ⊕ S)).symm y).symm

/-- At small widths the kernel is smooth on a common neighborhood. -/
theorem packed_smooth (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (B : ℝ) (l : S → Fin 2)
    (hv : ∀ c, radius (v c) = 1) (hx : Injective x) :
    ∃ U : Set (C ⊕ S → Point 2), IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, Injective y) ∧
      ∀ᶠ w in small C, ContDiffOn ℝ ∞ (packed K Δ B v w l) U := by
  obtain ⟨a, _, ha, _, _, hs⟩ := compact_apart (isCompact_singleton (x := x)) (by simpa using hx)
  have hxa := (hs x rfl).1
  let U := {y : C ⊕ S → Point 2 | ∀ k, radius (y k - x k) < a}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_radius.comp (by fun_prop)) continuous_const
  have hUa (y) (hy : y ∈ U) : Apart (4*a) y :=
    (hxa.near fun k => (hy k).le).mono (by linarith)
  refine ⟨U, hU, fun k => ?_, fun y hy => (hUa y hy).injective (by positivity), ?_⟩
  · rw [sub_self]
    simp only [radius, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
    exact ha
  · refine small_iff.mpr ⟨a, ha, fun w hw y hy => ?_⟩
    have he := ends_injective hv hw (hUa y hy) ha
    have hc : ContDiff ℝ ∞ fun y : C ⊕ S → Point 2 => ends v w y := by
      refine contDiff_pi.mpr ?_
      rintro (⟨c, b⟩ | s)
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ⊕ S => Point 2)
          (Sum.inl c)).contDiff.add contDiff_const
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ⊕ S => Point 2)
          (Sum.inr s)).contDiff
    refine ContDiffAt.contDiffWithinAt (contDiffAt_const.mul (ContDiffAt.sum fun s _ => ?_))
    exact contDiffAt_const.mul ((word_analytic h (labels s l) he).contDiffAt.comp y hc.contDiffAt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
