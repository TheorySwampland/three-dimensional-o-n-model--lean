module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Convolution
public import Mathlib.Tactic.Ring

/-! A forced response with an exponentially small increment inherits every rate strictly above the two decay ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open MeasureTheory Mixture
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped ENNReal

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {a : ℝ}
    {φ : Group3 →* Equiv.Perm A} {L : Module.End ℝ (Field 2 → A → ℝ)}
    {p : ℕ} {U V : Field 2 → A → ℝ}

private theorem triangle (U V : Field 2 → A → ℝ) (ω : Field 2) :
    Variation (U+V) ω ≤ Variation U ω + Variation V ω := by
  rw [Variation,Variation,Variation,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _

private theorem plus (hu : Tangent μ a φ U) (hv : Tangent μ a φ V) :
    Tangent μ a φ (U+V) := by
  obtain ⟨C,hC⟩ := hu.bounded
  obtain ⟨D,hD⟩ := hv.bounded
  refine ⟨fun b => (hu.inside b).add (hv.inside b),?_,fun ω => ?_,
    ⟨C+D,fun ω => (triangle U V ω).trans (add_le_add (hC ω) (hD ω))⟩⟩
  · filter_upwards [hu.symmetry,hv.symmetry] with ω h₁ h₂ g b
    exact congrArg₂ (· + ·) (h₁ g b) (h₂ g b)
  · simp only [Pi.add_apply,Finset.sum_add_distrib,hu.centered,hv.centered,add_zero]

private theorem cost_add (hu : Tangent μ a φ U) (hv : Tangent μ a φ V) (hp : 2 ≤ p) :
    lpNorm (Variation (U+V)) p μ.toMeasure ≤
      lpNorm (Variation U) p μ.toMeasure + lpNorm (Variation V) p μ.toMeasure := by
  have hm := variation_mem hu p
  have hn := variation_mem hv p
  apply le_trans _ (lpNorm_add_le (g := Variation V) hm (by exact_mod_cast (show 1 ≤ p by omega)))
  exact lpNorm_mono_real (hm.add hn) fun ω => by
    rw [Real.norm_of_nonneg (variation_nonneg _ _)]
    exact triangle _ _ ω

theorem forced (hc : Contraction μ a φ L) (hd : Damped μ a φ L p) (hp : 2 ≤ p)
    {r R : ℝ} (hr : 0 ≤ r) (hR : max (3/4:ℝ) r < R) :
    ∃ C ≥ (0:ℝ), ∀ (V Z : ℕ → Field 2 → A → ℝ) (M : ℝ), 0 ≤ M →
      Tangent μ a φ (V 0) → lpNorm (Variation (V 0)) p μ.toMeasure ≤ M →
      (∀ n, Tangent μ a φ (Z n)) →
      (∀ n, lpNorm (Variation (Z n)) p μ.toMeasure ≤ r^n * M) →
      (∀ n, V (n+1) = L (V n) + Z n) → ∀ n,
      lpNorm (Variation (V n)) p μ.toMeasure ≤ C * (R^n * M) := by
  obtain ⟨C,hC,hD⟩ := hd
  obtain ⟨D,hD₀,hconv⟩ := convolution hr hR
  have hc' := zero_le_one.trans hC
  have ha := (max_lt_iff.mp hR).1
  refine ⟨C * (1+D),by positivity,fun V Z M hM ht hv hz hu he n => ?_⟩
  have ht' (j : ℕ) : Tangent μ a φ (V j) := by
    induction j with
    | zero => exact ht
    | succ j ih => rw [he]; exact plus (hc.update _ ih) (hz _)
  have h (m k : ℕ) :
      lpNorm (Variation ((L^k) (V m))) p μ.toMeasure ≤
        C * (((3/4:ℝ)^(k+m) +
          ∑ j ∈ Finset.range m, (3/4:ℝ)^(k+(m-1-j)) * r^j) * M) := by
    induction m generalizing k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,add_zero]
      exact (hD _ ht k).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (by positivity)) hc')
    | succ m ih =>
      rw [he,map_add]
      have hw := cost_add (hc.iterate (hc.update _ (ht' m)) k).1
        (hc.iterate (hz m) k).1 hp
      rw [← mul_apply_eq_comp,← pow_succ] at hw
      have hh := (hD _ (hz m) k).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hu m) (by positivity)) hc')
      refine (hw.trans (add_le_add (ih (k+1)) hh)).trans_eq ?_
      have hs : ∑ j ∈ Finset.range m, (3/4:ℝ)^(k+1+(m-1-j))*r^j =
          ∑ j ∈ Finset.range m, (3/4:ℝ)^(k+(m-j))*r^j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [show k+1+(m-1-j) = k+(m-j) by have := Finset.mem_range.mp hj; omega]
      rw [hs,Finset.sum_range_succ,Nat.succ_sub_one,Nat.sub_self,Nat.add_zero,
        show k+1+m = k+(m+1) by omega]
      ring
  have ht'' := h n 0
  simp only [pow_zero,one_apply_eq_self,zero_add] at ht''
  refine ht''.trans ?_
  have hh := add_le_add (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) ha.le n) (hconv n)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hM) hc').trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
