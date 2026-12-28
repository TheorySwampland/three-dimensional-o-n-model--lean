module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Expansion

/-!
# Uniform Fourier cutoff on the selected angular charts

This gives the expansion at every height through N¹⁶, the real
trace estimate, and both comparisons with the retained modes. No
smoothness of the selection at a change of time axis is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Real (exp)

structure BoundedCharts (F : ℂ → ℂ) (N C : ℝ) : Prop where
  patches : Patches F N
  bound : ∀ a, |a| ≤ 2*N^16 → ∀ x, ‖row F a x‖ ≤ exp (C*N^17)

variable {F : ℂ → ℂ} {N C b L : ℝ}

namespace BoundedCharts

theorem uniform (hf : BoundedCharts F N C)
    (hN : 2000 ≤ N) (hc : 0 ≤ C) (hh : 16 * (C+126) ≤ N) :
    ∀ a, |a| ≤ 2*N^16 → ∀ x, ‖row F a x‖ ≤ size N :=
  fun a ha x => (hf.bound a ha x).trans (scaled_growth hN hc hh).1

theorem expansion (hf : BoundedCharts F N C)
    (hN : 2000 ≤ N) (hc : 0 ≤ C) (hh : 16 * (C+126) ≤ N)
    (hb : |b| ≤ N^16) (x : ℝ) :
    ‖row F b x - series N (transport (coeff (row F 0)) b) x‖ ≤ exp (-(N^9)) := by
  have h : 1 ≤ N := by linarith only [hN]
  have hw : 0 < width N := by unfold width; positivity
  have hw' : width N ≤ N^16 :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ h)).trans (one_le_pow₀ h)
  have hv := Charts.variation hf.patches hw hw' hb (Real.exp_pos _).le
    (Real.exp_pos _).le hf.bound
  refine hf.patches.approximation hN hb (hf.uniform hN hc hh) ?_ x
  exact fun u v => (hv u v).trans (add_le_add
    (mul_le_mul_of_nonneg_right (scaled_growth hN hc hh).2 (norm_nonneg _)) (shift_le hN))

theorem readings (hf : BoundedCharts F N C)
    (hN : 2000 ≤ N) (hc : 0 ≤ C) (hh : 16 * (C+126) ≤ N)
    {g : ℝ → ℝ} {w : ℝ} (hw : exp (-(64*N^7)) ≤ w)
    (he : ∀ x, ‖((w*g x : ℝ) : ℂ) - row F 0 x‖ ≤ exp (-(N^9))) :
    Trace N (coeff (row F 0)) g := by
  refine ⟨w, hw, fun θ => ?_⟩
  have h0 : transport (coeff (row F 0)) 0 = coeff (row F 0) := by
    funext k
    simp [transport]
  have hs := hf.expansion hN hc hh (b := 0) (by rw [abs_zero]; positivity) θ
  rw [h0] at hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ (row F 0 θ) _).trans
    ((add_le_add (he θ) hs).trans (trace_error hN))

theorem modes (hf : BoundedCharts F N C) (hN : 2000 ≤ N) (hb : b ∈ Icc 0 (N^16))
    (hl : 0 ≤ L) (hL : ∀ a, |a| = b → ∀ t, ‖row F a t‖ ≤ exp L) :
    CoeffBound N b (L+1) (coeff (row F 0)) := by
  intro k hk
  obtain ⟨a, ha, he⟩ := signed_height hb.1 k
  have hs := hf.patches.transport_le hN (ha.trans_le hb.2) (hL a ha) hk
  rw [norm_transport, show -4 * (k : ℝ) * a = 4 * |(k : ℝ)| * b by linarith only [he]] at hs
  have ht : tailCost N ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine hs.trans ?_
  rw [Real.exp_add]
  have h₁ : 1 ≤ exp L := Real.one_le_exp_iff.mpr hl
  linarith only [ht, h₁, mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos L).le]

theorem value (hf : BoundedCharts F N C) (hN : 2000 ≤ N) (hc : 0 ≤ C)
    (hh : 16 * (C+126) ≤ N) (hb : |b| ≤ N^16) (hl : 0 ≤ L)
    (ha : CoeffBound N |b| L (coeff (row F 0))) (x : ℝ) :
    ‖row F b x‖ ≤ exp (L + 4*N^2) := by
  have hs := hf.expansion hN hc hh hb x
  have ht (k : ℤ) (hk : k ∈ band N) :
      ‖transport (coeff (row F 0)) b k * wave k x‖ ≤ exp L := by
    rw [norm_mul, wave_norm, mul_one, norm_transport]
    have h : -4 * (k : ℝ) * b ≤ 4 * |(k : ℝ)| * |b| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (norm_nonneg _)).trans (ha _ hk)
  have hp : ‖series N (transport (coeff (row F 0)) b) x‖ ≤ (band N).card * exp L :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have he : exp (-(N^9)) ≤ exp L :=
    Real.exp_le_exp.mpr ((neg_nonpos.mpr (by positivity)).trans hl)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (hs.trans he) hp).trans ?_)
  rw [← one_add_mul, Real.exp_add, mul_comm (exp L)]
  exact mul_le_mul_of_nonneg_right (chart_card hN) (Real.exp_pos _).le

end BoundedCharts

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
