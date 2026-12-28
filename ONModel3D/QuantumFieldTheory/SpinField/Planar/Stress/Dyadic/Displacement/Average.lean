module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound

/-!
# Mirror error of a displaced average
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.LatticeMaximalCorrelation (shift_incr)

/-- Moving the support by one vector, keeping the mirror fixed. -/
theorem change_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    {l : ℕ} (hr : 8*r ≤ s) (hl : 8*l ≤ s) (hs : 0 < s) {u : Site} (hu : u ∈ box l) :
    mirror ν (shift u X - X) s ≤ (3 * rate * l / s) * mirror ν X (s/2) := by
  have hF (w : Site) (hw : w ∈ box l) : InBox ν s (shift w X) :=
    (hX.move hν hw).enlarge (by omega)
  have he (w : Site) (hw : w ∈ box l) (i : Fin 3) (_ : w + step i ∈ box l) :
      mirror ν (shift (w + step i) X - shift w X) s ≤ rate / s * mirror ν X (s/2) := by
    rw [← shift_shift, ← shift_sub]
    exact (shift_le hν (hX.difference hν i) (by omega : r+1 ≤ s-l)
      (by omega : s-l+l ≤ s) hw).trans
      (gradient_with_margin hν hX (by omega : r ≤ s/2)
        (by omega : s/2 < s-l) (by omega : s ≤ 8*((s-l)-s/2)) hs i)
  have hB := mul_nonneg (div_nonneg rate_pos.le (Nat.cast_nonneg s)) (mirror_nonneg ν X (s/2))
  have h := path_le hν hF hB he hu
  rw [shift_zero] at h
  exact h.trans_eq (by ring)

variable {ι : Type*} {S : Finset ι} {f : ι → Site} {l : ℕ}

def average (S : Finset ι) (f : ι → Site) (X : Observable) : Observable :=
  (S.card : ℝ)⁻¹ • ∑ a ∈ S, shift (f a) X

theorem average_apply (S : Finset ι) (f : ι → Site) (X : Observable)
    (σ : SpinConfiguration 2) :
    average S f X σ = (S.card : ℝ)⁻¹ * ∑ a ∈ S, shift (f a) X σ := by
  simp only [average, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

theorem average_support (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hf : ∀ a ∈ S, f a ∈ box l) : InBox ν (r+l) (average S f X) :=
  (InBox.sum fun a ha => hX.move hν (hf a ha)).smul _

/-- This bound has no dependence on the number of translates. -/
theorem average_error (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hr : 8*r ≤ s) (hl : 8*l ≤ s) (hs : 0 < s)
    (hS : S.Nonempty) (hf : ∀ a ∈ S, f a ∈ box l) :
    mirror ν (X - average S f X) s ≤ (3 * rate * l / s) * mirror ν X (s/2) := by
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have he : X - average S f X =
      (S.card : ℝ)⁻¹ • ∑ a ∈ S, (X - shift (f a) X) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, inv_smul_smul₀ hc.ne']
    rfl
  have hF (a) (ha : a ∈ S) : InBox ν s (X - shift (f a) X) :=
    (hX.enlarge (by omega : r ≤ s)).sub ((hX.move hν (hf a ha)).enlarge (by omega))
  rw [he, Shell.mirror_smul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
  refine (sum_le hν hF).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← neg_sub]
  simp only [mirror, Pi.neg_apply, neg_mul_neg]
  exact change_le hν hX hr hl hs (hf a ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
