module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

/-! Let the outer approximation depend on the full inner
norm. This preserves the mixed limit even for inner observations
with no common second-moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {v : Magnetic Q} {A : ℕ → Magnetic Q}

theorem sequence (hv : Germ a v) (h : Tendsto (fun m => ⟪A m,v⟫_ℝ) atTop (𝓝 1)) :
    ∃ L : ℕ → Test, (∀ m, Annular a (L m)) ∧
      Tendsto (fun m => probe Q (L m)) atTop (𝓝 v) ∧
      Tendsto (fun m => ⟪A m,probe Q (L m)⟫_ℝ) atTop (𝓝 1) := by
  let δ (m : ℕ) := 1/(m+1:ℝ)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose L hL hl using fun m => hv.approx
    (show 0 < δ m / (1+‖A m‖) by unfold δ; positivity)
  have hb (m) : (1+‖A m‖) * ‖v - probe Q (L m)‖ ≤ δ m :=
    ((lt_div_iff₀' (by positivity : 0 < 1+‖A m‖)).mp (hl m)).le
  refine ⟨L,hL,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
    (fun _ => dist_nonneg) ?_ ht),?_⟩
  · intro m
    rw [dist_comm,dist_eq_norm]
    exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))).trans
      (hb m)
  have hz : Tendsto (fun m => ⟪A m,probe Q (L m)⟫_ℝ - ⟪A m,v⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) ht
    rw [← inner_sub_right,Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _)).trans (hb m)
  simpa only [zero_add,sub_add_cancel] using hz.add h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
