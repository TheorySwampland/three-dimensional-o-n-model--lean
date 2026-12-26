module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Derivative
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Derivative
import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Diagonal

/-! On a finite graph with identical row sums in a homogeneous field,
the row losses coincide by uniqueness of the derivative. Thus the
averaged differential estimate of disorder/average.md bounds a single
row, including its normalization by the square of the field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass

open Finset
open Probe (loss row row_deriv)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {C D t h : ℝ} {A : Frame N V E D} {S : ℝ → ℝ}

theorem row_pos (A : Frame N V E D) (x : V) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < row A 1 x t := by
  have hf (y : V) : 0 ≤ (t • (1 : V → ℝ)) y ∧ (t • (1 : V → ℝ)) y ≤ 1 := by
    simpa using And.intro ht ht'
  refine ((Torus.floor_pos N D).trans_le (Torus.diagonal A hf x)).trans_le ?_
  simp only [row, Pi.one_apply, one_mul]
  exact single_le_sum (fun y _ => Probe.T_nonneg A _ x y) (mem_univ x)

theorem loss_eq (hr : ∀ x, row A 1 x = S) (ht : 0 < t) (x y : V) :
    loss A 1 x t = loss A 1 y t := by
  have hd (z : V) : HasDerivAt S (-(loss A 1 z t) / t) t :=
    hr z ▸ row_deriv A 1 z ht
  exact neg_injective ((div_left_inj₀ ht.ne').mp ((hd x).unique (hd y)))

theorem loss_le (hr : ∀ x, row A 1 x = S) (o : V) (ht : 0 < t)
    (ha : A.delta (t • (1 : V → ℝ)) ≤ C * ∑ x, (A.m (t • (1 : V → ℝ)) x) ^ (16/5 : ℝ)) :
    t ^ 2 * loss A 1 o t ≤ C * (t * S t) ^ (16/5 : ℝ) := by
  have he : A.delta (t • (1 : V → ℝ)) = ∑ _x : V, t ^ 2 * loss A 1 o t := by
    refine sum_congr rfl fun x _ => ?_
    rw [loss_eq hr ht o x]
    simp only [loss, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, one_mul, mul_sum, sq]
  rw [he] at ha
  simp only [Probe.m_row, hr, sum_const, card_univ, nsmul_eq_mul] at ha
  have : Nonempty V := ⟨o⟩
  rw [mul_left_comm C] at ha
  exact le_of_mul_le_mul_left ha (Nat.cast_pos.mpr Fintype.card_pos)

theorem finite_bound (o : V) (hr : ∀ x, row A 1 x = S) (hC : 0 < C)
    (ha : ∀ f : V → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      A.delta f ≤ C * ∑ x, (A.m f x) ^ (16/5 : ℝ))
    (hh : 0 < h) (hh' : h ≤ 1) :
    1 ≤ (S 0 ^ (-(11/5 : ℝ)) + 11/5 * C * h ^ (6/5 : ℝ)) * S h ^ (11/5 : ℝ) := by
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 h) : 0 < S t := by
    rw [← hr o]
    exact row_pos A o ht.1 (ht.2.trans hh')
  have hc : Continuous S := hr o ▸ Probe.continuous_row A 1 o
  refine multiply_power (hp h ⟨hh.le, le_rfl⟩) (inverse_power_le (D := loss A 1 o)
    hC hh hc.continuousOn hp (fun t ht => hr o ▸ row_deriv A 1 o ht.1) ?_)
  intro t ht
  exact loss_le hr o ht.1 (ha _ fun x => by simpa using And.intro ht.1.le (ht.2.le.trans hh'))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass
