module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice.Resample
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice.Factor
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Conditional estimates for the box with arbitrary admissible
exterior fields give estimates on the periodic graph with the same
wall. No size or sign restriction on the wall field is needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice

open PhaseDiagram
open PhaseDiagram.Decay.Radial (rad)
open ExternalField (Profile axial)
open FixedCenter.Large.Response (tilt continuous_tilt)
open LeeYang (mean)
open Wire (wall face)
open LayerBridge.Capacity (mean_neg)
open QuantumFieldTheory.SpinField.Critical.Activation (neighborhood_box)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β u : ℝ} {r : ℕ}

/-- A uniform upper bound at fixed exterior spins passes to the periodic law. -/
theorem upper (hβ : 0 ≤ β) (j : Fin N) (h b : ℝ) {p : Site →+ T}
    (hi : Set.InjOn p (box (r+2) : Set Site)) {F : Pattern N (box r) → ℝ} (hF : Continuous F)
    (hu : ∀ w : Profile N, (∀ x ∈ box r, ∀ k, |w x k - axial j h x k| ≤ 6 * β) →
      (∀ x ∈ box r, rad x < r → w x = axial j h x) →
      mean (ShortArm.Wall.add (ExternalField.action β (box r) w 0) j (face r) b) F ≤ u) :
    mean (ShortArm.Wall.add (tilt β p j h) j ((wall r).image p) b)
      (fun σ => F (fun x => σ (p x.val))) ≤ u := by
  have hp : Set.InjOn p (neighborhood (box r) : Set Site) :=
    hi.mono ((neighborhood_box r).trans (Pressure.box_succ _))
  let e := patchEmbedding p (box r) (hp.mono (subset_neighborhood _))
  refine resample e (ShortArm.Wall.add_continuous (continuous_tilt β p j h) _ _ _) hF ?_
  intro σ
  let τ := extendPeriod p σ
  let w := Window.profile β j h (box r) τ
  obtain ⟨c,hc,he⟩ := factor β j h b hp σ
  refine ⟨ShortArm.Wall.add (ExternalField.action β (box r) w 0) j (face r) b, c,
    ShortArm.Wall.add_continuous (ExternalField.Upper.continuous_action ..) _ _ _, hc.le, ?_,
    hu w (Window.profile_le hβ j h r τ) (Window.profile_inner β j h r τ)⟩
  intro η
  rw [he, Window.profile_weight β j h (box r) τ η]
  rw [ShortArm.Wall.add, Real.exp_add]

/-- A uniform lower bound at fixed exterior spins passes to the periodic law. -/
theorem lower (hβ : 0 ≤ β) (j : Fin N) (h b : ℝ) {p : Site →+ T}
    (hi : Set.InjOn p (box (r+2) : Set Site)) {F : Pattern N (box r) → ℝ} (hF : Continuous F)
    (hl : ∀ w : Profile N, (∀ x ∈ box r, ∀ k, |w x k - axial j h x k| ≤ 6 * β) →
      (∀ x ∈ box r, rad x < r → w x = axial j h x) →
      u ≤ mean (ShortArm.Wall.add (ExternalField.action β (box r) w 0) j (face r) b) F) :
    u ≤ mean (ShortArm.Wall.add (tilt β p j h) j ((wall r).image p) b)
      (fun σ => F (fun x => σ (p x.val))) := by
  rw [← neg_le_neg_iff, ← mean_neg]
  refine upper hβ j h b hi (F := fun η => -F η) hF.fun_neg ?_
  intro w hw ha
  rw [mean_neg, neg_le_neg_iff]
  exact hl w hw ha

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice
