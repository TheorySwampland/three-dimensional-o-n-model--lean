module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Chain
import Mathlib.Tactic.Positivity

/-! Uniform derivative bounds for the composed profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ}


def uniformPrice (p K : ℝ) (n : ℕ) (H : ℝ) :=
  ∀ {w : Window} {L : ℝ} {c x : Point 2} {b : State w}
    {R : State w → ℝ} {F : Frame} {C : ℝ}, Arcs w L c x b R F K p C →
    0 < w.f → 1 ≤ L → ∀ A > (0:ℝ), ∀ v : Fin n → State w, (∀ i, Grade w c (v i) A) →
      |iteratedFDeriv ℝ n R b v| ≤ H*A^n*C

theorem common (m : ℕ) (hp : 0 < p) (hK : 0 ≤ K) :
    ∃ H ≥ (1:ℝ), ∀ j, 0 < j → j ≤ m → uniformPrice p K j H := by
  induction m with
  | zero => exact ⟨1,le_rfl,fun j hj hj' => False.elim (hj.not_ge hj')⟩
  | succ m ih =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨B,hB,hb⟩ := derivatives (m+1) (Nat.succ_pos _) hp hK
    refine ⟨max D B,hD.trans (le_max_left ..),?_⟩
    intro j hj hj' w L c x b R F C h hf hL A hA v hv
    rcases eq_or_lt_of_le hj' with rfl|hl
    · exact (hb h hf hL A hA v hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) h.nonneg)
    exact (hd j hj (Nat.le_of_lt_succ hl) h hf hL A hA v hv).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) h.nonneg)

theorem compose {u : E → State w} {r : State w → ℝ} {p₀ : E}
    (h : Arcs w L c x (u p₀) r F K p C) (hu : ContDiff ℝ ∞ u)
    (hf : 0 < w.f) (hL : 1 ≤ L) (hn : 0 < n) (hN : n ≤ m)
    (hH : 1 ≤ H) (hA : 1 ≤ A)
    (hc : ∀ j, 0 < j → j ≤ m → uniformPrice p K j H)
    (hg : ∀ j, 0 < j → j ≤ m → ∀ V : Fin j → E, (∀ i, ‖V i‖ ≤ 1) →
      Grade w c (iteratedFDeriv ℝ j u p₀ V) A)
    (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ n (r ∘ u) p₀ v| ≤ orderPrice n * (H*A^m*C) := by
  rw [chain hu h.smooth]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [orderPrice,← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  have hl := s.length_le.trans hN
  refine (hc _ (s.length_pos hn) hl h hf hL A (zero_lt_one.trans_le hA) _
    (fun i => hg _ (s.partSize_pos i) ((s.partSize_le i).trans hN) _ (fun j => hv _))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hA hl) (zero_le_one.trans hH)) h.nonneg

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
