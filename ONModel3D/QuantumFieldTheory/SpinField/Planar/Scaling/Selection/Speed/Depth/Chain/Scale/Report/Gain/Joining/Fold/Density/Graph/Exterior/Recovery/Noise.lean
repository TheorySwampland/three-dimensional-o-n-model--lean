module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Trial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A diagonal of real trials with unbounded precision has negligible residual. The spare time weight controls the column and forcing outside the finite window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet Network Resolve
open Selection.Path Selection.Path.Series
open scoped Classical Topology

variable (out : Bool)
variable {P Z X D E : Type}
    [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k n : ℕ} {γ η : ℝ}
    {T : Line.Trace X P} {W : Line.Trace X Z}
    {H : E →L[ℝ] E}
    {L : Table.Map P →L[ℝ] E →L[ℝ] E} {M : Table.Map Z →L[ℝ] E →L[ℝ] E}
    {c d : ℕ → ℝ} {J : Family ℕ X (Both (D →L[ℝ] E))}
    {u : ℕ → Signal X D E}

local notation "Hist" => Both (D →L[ℝ] E)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

section

variable {N R : ℕ → ℕ} {r : Weights k γ η}

theorem rough (hw : PositiveScale l w) (r : Weights k γ η)
    (hn : ∀ᶠ s in l, n ≤ N s)
    (h : ∀ᶠ s in l, Trial out w η k H L M c d T W J s (b s) (N s) (R s) (tests u s)) :
    Order l w r.rate (-1) (u n) := by
  intro i
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [h,hn,hw.pos] with s hs ht hp x hx y hy t
  rw [one_mul,zpow_neg_one]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
    (r.interval i).1.le (r.interval i).2.le)).trans ?_
  exact hs.small n ht x hx y hy t

theorem trial_tail (hw : PositiveScale l w) (hb : Tendsto b l atTop)
    (hη : η ∈ Set.Ioo (0:ℝ) 1) (r : Weights k γ η)
    (hJ : BoundedCoeff l J) (n i R : ℕ) (H : E →L[ℝ] E) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : D, ‖y‖ ≤ 1 →
      ∀ t, ¬ Inside w b s t → ∀ z : E, ‖z‖ ≤ (w s)⁻¹ →
        weight (r.rate i) t * ‖H z - reading η J n s x y t‖ ≤ C*w s ^ R := by
  obtain ⟨a,ha,h⟩ := uniform_coeff hJ
  have h₁ := r.interval i
  have h₂ : r.rate i/η ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos h₁.1 hη.1,(div_lt_one hη.1).mpr (r.room i)⟩
  refine ⟨‖H‖+a n,add_nonneg (norm_nonneg _) (ha n).le,?_⟩
  filter_upwards [hw.pos,h n,growing hw hb h₁ (R+1),growing hw hb h₂ R]
    with s hs h₀ hp ht x hx y hy t he z hz
  have hj : (b s:ℝ)*window w s ≤ (t.natAbs:ℝ) := by
    have hv := lt_of_not_ge (show ¬ |(t:ℝ)| ≤ (b s:ℝ)*window w s from he)
    simpa using hv.le
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (weight_pos h₁.1 t).le).trans ?_
  rw [mul_add,add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul (hp _ hj) (H.le_opNorm_of_le hz) (norm_nonneg _)
      (pow_pos hs _).le).trans_eq ?_
    rw [pow_succ]
    calc
      _ = ‖H‖ * w s ^ R * (w s * (w s)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hs.ne',mul_one]
  have hd := (h₀ x).trans
    (mul_le_of_le_one_right (ha n).le (pow_le_one₀ (norm_nonneg _) hx))
  have hu := (rated_unweight hη.1 (J s n (fun _ => x)) y t).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hd)
  have hr : weight (r.rate i) t = weight (r.rate i/η) t * weight η t := by
    rw [weight_ratio,mul_assoc,inv_mul_cancel₀ (weight_pos hη.1 t).ne',mul_one]
  rw [hr,mul_assoc,mul_comm (a n)]
  exact mul_le_mul (ht _ hj) hu
    (mul_nonneg (weight_pos hη.1 _).le (norm_nonneg _)) (pow_pos hs _).le

end

section

variable {N R : ℕ → ℕ}

theorem noise (hw : PositiveScale l w) (hb : Tendsto b l atTop)
    (hη : η ∈ Set.Ioo (0:ℝ) 1) (r : Weights k γ η)
    (hJ : BoundedCoeff l J)
    (hn : ∀ᶠ s in l, n ≤ N s) (hm : ∀ᶠ s in l, N s ≤ m s) (hr : Tendsto R l atTop)
    (h : ∀ᶠ s in l, Trial out w η k H L M c d T W J s (b s) (N s) (R s) (tests u s)) :
    Negligible l w r.rate (residual H (motion out w b m k 1 L c T)
      (motion out w b m k 0 M d W) u (reading η J) n) := by
  intro a
  refine Order.lower (m := (a.toNat:ℤ)) ?_ hw (by omega)
  intro i
  obtain ⟨C,hC,h₁⟩ := trial_tail hw hb hη r hJ n i a.toNat H
  refine ⟨max 1 C,zero_le_one.trans (le_max_left ..),?_⟩
  filter_upwards [h₁,hw.pos,hw.zero.eventually_le_const zero_lt_one,
    hn,hm,hr.eventually_ge_atTop a.toNat,h] with s ht hs hp hN hM hR he
  rw [zpow_natCast]
  intro x hx y hy t
  simp only [residual,Pi.sub_apply,Pi.add_apply]
  by_cases hi : Inside w b s t
  · rw [full_in out hi,full_in out hi]
    let z := defect out k H L M c d T W s (m s) n x t (depth w (b s) s)
      (fun j => u j s x y)
    change weight (r.rate i) t * ‖z - reading η J n s x y t‖ ≤ _
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (r.interval i).1.le (r.room i).le t.natAbs) (norm_nonneg _)).trans ?_
    change weight η t * ‖z - reading η J n s x y t‖ ≤ _
    rw [← Real.norm_of_nonneg (weight_pos hη.1 t).le,← norm_smul,smul_sub,
      reading,unweight,smul_inv_smul₀ (weight_pos hη.1 t).ne']
    exact (he.bound n hN (m s) hM x hx y hy t hi).trans
      ((pow_le_pow_of_le_one hs.le hp hR).trans
        (le_mul_of_one_le_left (pow_pos hs _).le (le_max_left ..)))
  rw [full_out out _ _ _ _ _ _ _ _ _ _ _ _ hi,full_out out _ _ _ _ _ _ _ _ _ _ _ _ hi,
    sub_zero,add_zero]
  exact (ht x hx y hy t hi _ (he.small n hN x hx y hy t)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_pos hs _).le)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
