module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Word

/-! The geometric window is independent of the printed template
index and of the existence of a label for the empty diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow Real
open QFTInfra.Foundation (Point radius)
open Graph.Measure (Scope)
open scoped Classical

variable {κ : Type} {F : Frame κ} {t₀ t : F.Tone} {v : Flow.Family}
    {A B : ℝ} {z ξ : Point 2} {a j : ℤ} {m : ℕ}
    (hf : Fit F) (hA : 2 ≤ A) (hB : reserve F * A ≤ B)
    (ha : |(a:ℝ)| ≤ A) (hj : |(j:ℝ)| ≤ A) (hm : (m:ℝ) ≤ A)
    (hz : radius (z + F.period^a • ξ - origin t₀) ≤ exp A)

local notation "g" => (ξ,F.tone j)

include hf hA hB ha hj hm hz

theorem placed (i : Fin F.ends.count) (hp : Room.Proper F (inside F g m i))
    (hn : (inside F g m i).1 ≠ 0) :
    ∃ u, Scope t₀ u z a (inside F g m i) B := by
  obtain ⟨u,hu⟩ := Reconcile.Projection.exists_tone hn hp.legal hp.tuned
  have h₁ : 1 ≤ A := one_le_two.trans hA
  have h₀ := zero_le_one.trans h₁
  have hr := le_mul_of_one_le_left h₀ (reach_one F)
  obtain ⟨hl,hu'⟩ := radii F h₀ ha hj
  refine ⟨u,widen (Extent.limb hf i (zero_le_one.trans (reach_one F)) h₁ hu
    (hm.trans hr) hl hu' (hz.trans (exp_le_exp.mpr hr))) ?_⟩
  exact (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) h₀).trans hB

theorem attached (i : Fin F.ends.count) (hs : Scope t₀ t z a v A)
    (hp : Room.Proper F (Flow.join v (inside F g m i)))
    (hn : (Flow.join v (inside F g m i)).1 ≠ 0) :
    ∃ u, Scope t₀ u z a (Flow.join v (inside F g m i)) B := by
  obtain ⟨u,hu⟩ := Reconcile.Projection.exists_tone hn hp.legal hp.tuned
  have h₁ : 1 ≤ A := one_le_two.trans hA
  have h₀ := zero_le_one.trans h₁
  have hr := le_mul_of_one_le_left h₀ (reach_one F)
  obtain ⟨hl,hu'⟩ := radii F h₀ ha hj
  refine ⟨u,widen (Extent.joined hf i (zero_le_one.trans (reach_one F)) h₁ (widen hs hr) hu
    (hm.trans hr) hl hu' (hz.trans (exp_le_exp.mpr hr))) ?_⟩
  exact (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) h₀).trans hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
