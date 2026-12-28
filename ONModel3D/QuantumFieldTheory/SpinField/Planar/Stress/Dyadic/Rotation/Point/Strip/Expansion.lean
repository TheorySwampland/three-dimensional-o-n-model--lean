module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Price

/-!
# The short Fourier series at any interior height

For the retained frequencies move the contour to height zero.
For each omitted frequency move in the favorable direction to the
edge of the wider strip. The finite Fejér estimate then applies to
the difference on the original horizontal line.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Real (exp)

variable {F : ℂ → ℂ} {b N : ℝ} {k : ℤ}

theorem Transfer.mono {H ε ε' : ℝ} (h : Transfer F H ε) (he : ε ≤ ε') :
    Transfer F H ε' := fun k a b ha hb hk => (h k a b ha hb hk).trans he

def Patches (F : ℂ → ℂ) (N : ℝ) :=
  Charts F (N^16) (width N) (seamCost N)

theorem Patches.shift (hf : Patches F N) (hN : 2000 ≤ N) :
    Transfer F (N^16) (shiftCost N) := by
  obtain ⟨m, hm, hw, hs⟩ := contour_cost hN
  exact (Charts.transfer hf (Real.exp_pos _).le hm hw).mono hs

theorem Patches.retained (hf : Patches F N) (hN : 2000 ≤ N) (hb : |b| ≤ N^16)
    (hk : k ∈ band N) :
    ‖coeff (row F b) k - transport (coeff (row F 0)) b k‖ ≤ tailCost N :=
  ((hf.shift hN).low (Real.exp_pos _).le hb _).trans (low_cost hN hk)

theorem Patches.truncation (hf : Patches F N) (hN : 2000 ≤ N) (hb : |b| ≤ N^16)
    (hm : ∀ a, |a| ≤ 2*N^16 → ∀ x, ‖row F a x‖ ≤ size N) (k : ℤ) :
    ‖coeff (row F b) k - if k ∈ band N then transport (coeff (row F 0)) b k else 0‖ ≤
      tailCost N := by
  by_cases hk : k ∈ band N
  · rw [ite_eq_left hk]
    exact hf.retained hN hb hk
  rw [ite_eq_right hk, sub_zero]
  exact ((hf.shift hN).high hb (fun s hs => hm s hs.le) _).trans (high_cost hN hk)

theorem Patches.transport_le (hf : Patches F N) (hN : 2000 ≤ N) (hb : |b| ≤ N^16)
    {M : ℝ} (hm : ∀ x, ‖row F b x‖ ≤ M) (hk : k ∈ band N) :
    ‖transport (coeff (row F 0)) b k‖ ≤ M + tailCost N := by
  have hh := hf.retained hN hb hk
  rw [norm_sub_rev] at hh
  rw [add_comm M]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hh (coeff_bound M hm k))

theorem Patches.approximation (hf : Patches F N) (hN : 2000 ≤ N) (hb : |b| ≤ N^16)
    (hm : ∀ a, |a| ≤ 2*N^16 → ∀ x, ‖row F a x‖ ≤ size N)
    (hv : Variation (row F b) (size N) (shiftCost N)) (x : ℝ) :
    ‖row F b x - series N (transport (coeff (row F 0)) b) x‖ ≤ exp (-(N^9)) := by
  have hb' : |b| ≤ 2*N^16 := hb.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have hs : tailCost N ≤ size N := by
    rw [tailCost, size, Real.exp_le_exp]
    linarith only [show 0 ≤ N^18 by positivity]
  have ha (k : ℤ) (hk : k ∈ band N) :
      ‖transport (coeff (row F 0)) b k‖ ≤ 2 * size N :=
    (hf.transport_le hN hb (hm b hb') hk).trans (by rw [two_mul]; gcongr)
  exact (Harmonic.approximation ((Charts.toReadable hf).integrable b) hv (Real.exp_pos _).le
    (δ := delta N) (Real.exp_pos _) (countMean_pos N) ha
    (fun k _ => hf.truncation hN hb hm k) x).trans (final_cost hN (norm_cost hN) le_rfl)

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
