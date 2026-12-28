module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Given

/-! # Uniform bound on a pin density at every exterior configuration -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : ℕ} {c : Site} {S Ω : Finset Site}

namespace Field

theorem raw_eq_given (o : ↥Ω) (hs : 1 ≤ s) (hi : S ⊆ move c (box s))
    (hΩ : outer s c ⊆ Ω) (t : Circle) (σ : SpinConfiguration 2) :
    raw s c S t σ =
      given (region Ω S) (region Ω (wall s c)) (W Ω) (fun _ => t) (points Ω σ) := by
  let r := fun _ : Unit => s
  let d := fun _ : Unit => c
  have hf := family (K := Unit) (r := r) (d := d) (A := fun _ => S) (fun _ => hs) (fun _ => hi)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => hΩ)
  have he (D : Finset Site) : unionOf (fun _ : Unit => D) = D := by ext; simp
  have h := sample_prod_eq_given hf o (fun _ => t) (fun _ => t) (fun _ _ _ => rfl)
  simp only [Fintype.prod_unique, he, r, d] at h
  rw [← h]
  have hx (i : Site) (hi : i ∈ (wall s c : Set Site)) :
      σ i = fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm (points Ω σ)) i := by
    rw [fillRegion, dite_eq_left (hΩ (wall_subset _ _ hi))]
    exact (XY.point.symm_apply_apply (σ i)).symm
  unfold sample raw
  rw [mass_depends _ S _ _ hx, mass_depends _ ∅ _ _ hx]

theorem raw_le {C : ℝ} (o : ↥Ω) (hs : 1 ≤ s) (hi : S ⊆ move c (box s))
    (hΩ : outer s c ⊆ Ω) (h : Angle.UniformCross Ω S (wall s c) C)
    (t : Circle) (σ : SpinConfiguration 2) :
    raw s c S t σ ≤ Real.exp (2 * C) * p Ω S := by
  have hd := core_disjoint hs hi
  have hb := NonGaussian.Threshold.betaChi_pos.le
  have he := (h.pinBound_le hd hb le_rfl).givenConst (region_disjoint hd)
    (fun _ => hb) (Real.exp_pos _).le t (points Ω σ)
  rw [marginal, pinned_graph_const] at he
  rw [raw_eq_given o hs hi hΩ]
  exact he

end Field

open Thin.Field

/-- The exterior need not follow the free law in this pointwise bound. -/
theorem pin_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ (c : Site) (S : Finset Site),
      S ⊆ move c (box s) → ∀ t σ, pin ν s c S t σ ≤ C := by
  obtain ⟨A, _, hA⟩ := Angle.uniformCross_wall_moved ht
  refine ⟨Real.exp (2 * A), Real.exp_pos _, ?_⟩
  intro s hs c S hi t σ
  apply (div_le_iff₀ (integral_raw_pos ν s c S t)).mpr
  apply ge_of_tendsto ((tendsto_p hν hs hi t).const_mul (Real.exp (2 * A)))
  filter_upwards [eventually_subset_box (outer s c)] with m hm
  exact raw_le ⟨0, origin_mem m⟩ hs hi hm (hA s hs c (box m) S hi) t σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
