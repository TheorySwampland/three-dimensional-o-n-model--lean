module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Count

/-! The common mesh satisfies the size and separation hypotheses of the mirror estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Filter

variable {A ε b b' s : ℝ} {R r k K g W : ℕ} {p : ℤ} {M : Mesh A R r p ε}

theorem enlarge_low {o : Site} {d : ℕ} {E : Site → Site → ℝ} (h : Low o d k b E)
    (hb : b ≤ b') : Low o d k b' E :=
  ⟨h.side, h.support, fun x y => (h.bound x y).trans
    (div_le_div_of_nonneg_right hb (by positivity)), h.symmetric, h.square, h.keep⟩

theorem enlarge_shift {a : ℤ → ℝ} (h : Shift K b a) (hb : b ≤ b') : Shift K b' a :=
  ⟨h.zero, h.symmetric, h.range, h.bound.trans hb, h.kill⟩

theorem Scales.separated (h : Scales A R r g W) (hs : 0 ≤ s) (hA : 4 ≤ (A-3)*s) :
    (W:ℝ) * ((R:ℝ)/W)^(-s) ≤ g := by
  have hR := (Nat.cast_pos (α := ℝ)).mpr h.radius
  have hg := (Nat.cast_pos (α := ℝ)).mpr h.first
  have hW := (Nat.cast_pos (α := ℝ)).mpr h.W_pos
  have h₁ : (W:ℝ) / g ≤ ((R:ℝ)/W)^s := by
    refine h.spread.trans (le_trans ?_ (Real.rpow_le_rpow (by positivity) h.ratio_ge hs))
    rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    exact exp_mono h.r_pos (by simpa)
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ hg).mp h₁

theorem Scales.shrink (hA : 10 ≤ A) (N₀ : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ {R g W : ℕ}, Scales A R r g W → N₀ * W ≤ R := by
  filter_upwards [exp_const (N₀:ℝ) (by linarith : 0 < A-3)] with r hr R g W h
  exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr h.W_pos)).mp (hr.trans h.ratio_ge)

theorem Scales.long (h : Scales A R r g W) (hs : 0 ≤ s) (hA : 2 ≤ (A-3)*s) :
    (r:ℝ)^2 ≤ ((R:ℝ)/W)^s := by
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h.ratio_ge hs)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
  exact exp_mono h.r_pos (by simpa)

theorem Scales.ratio_top (h : Scales A R r g W) :
    (R:ℝ)/W ≤ (r:ℝ)^(A+2) :=
  (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr h.first)
    (Nat.cast_le.mpr h.le)).trans h.ratio_le

namespace Basis

variable (P : Basis M k b)

include P in
theorem nine : b ≤ 9*b := by linarith [P.bound]

theorem layers : Layers p M.g M.W R k ε (9*b) (fun _ => origin p) M.S M.w M.d
    (fun l => P.E (M.d l)) := by
  have h := P.bound
  refine ⟨M.depths, M.apart, M.range, M.full, M.side_le_width, ?_, ?_,
    fun l => .inl (enlarge_low (P.low _ (M.side_pos l)) P.nine)⟩
  · intro l
    rw [M.side_eq l]
    refine (dyadic_max _).trans (max_le_max le_rfl ?_)
    exact le_mul_of_one_le_left (by unfold ideal; positivity) (by linarith)
  · exact fun l => (M.side_large l).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {a : ℤ → ℝ}

/-- The one-sided correction that puts the scalar product into the translated
overlap of the ordinary layers. -/
def shift (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (K : ℕ) (a : ℤ → ℝ) :=
  Mirror.correction i j ν R K p M.S M.w (fun l => P.E (M.d l)) a

theorem shift_support :
    DependsOn (P.shift i j ν K a) {x | p ≤ x 0} := by
  intro σ τ he
  refine Mirror.correction_support P.layers fun x hx => he x ?_
  change p + M.g ≤ x 0 at hx
  exact le_trans (le_add_of_nonneg_right (Int.natCast_nonneg _)) hx

theorem dot_shift (ha : Shift K b a) (σ : SpinConfiguration N) :
    Table.Moment.overlap (fun σ j' => P.forward (signalAt i j ν R) j' σ)
      (P.shift i j ν K a) (σ, flip p σ) =
        overlap i j ν R K p M.S M.w (fun l => P.E (M.d l)) a σ := by
  rw [Table.Moment.overlap, P.forward_dot, Mirror.overlap_split P.layers (enlarge_shift ha P.nine)]
  exact congrArg (· + _) (congrArg (· + _) (sum_congr rfl fun l _ =>
    (Mirror.projected_pair (P.low _ (M.side_pos l)) (M.full l) σ (flip p σ)).symm))

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
