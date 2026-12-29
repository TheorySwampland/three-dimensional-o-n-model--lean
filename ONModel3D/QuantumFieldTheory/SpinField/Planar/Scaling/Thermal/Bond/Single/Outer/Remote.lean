module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Across

/-! The translated pair stays an admissible exterior window throughout
the dyadic approach. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {Q : FieldLaw 2} {Δ d a : ℝ} {hQ : HasProducts Q}

open Infrared Infrared.Correlation Pulse
open QFTInfra.Foundation

theorem shifted_active {X : Pulse} (ha : Active X.pair) :
    Active (before X).pair := by
  have ht {g : RealTest} (hg : Collision.Window g) : Collision.Window (pullback g) :=
    ⟨hg.1.comp_homeomorph (Homeomorph.subRight (-centerPoint)),fun x => hg.2 (x- -centerPoint)⟩
  refine ⟨⟨ht ha.admissible.1,ht ha.admissible.2⟩,?_,?_⟩
  · let T := Homeomorph.subRight (-centerPoint)
    change Disjoint (tsupport (⇑X.pair.1 ∘ T)) (tsupport (⇑X.pair.2 ∘ T))
    rw [tsupport_comp_eq_preimage,tsupport_comp_eq_preimage]
    exact Disjoint.preimage T ha.disjoint
  obtain ⟨u,hu⟩ := ha.positive
  refine ⟨fun i => u i - centerPoint,?_⟩
  change 0 < X.pair.1 (u 0 - centerPoint - -centerPoint) *
    X.pair.2 (u 1 - centerPoint - -centerPoint)
  rwa [sub_neg_eq_add,sub_add_cancel,sub_neg_eq_add,sub_add_cancel]

theorem leg_support (Δ : ℝ) (s : Spacing) (g : RealTest) :
    tsupport ⇑(leg Δ s g) ⊆ (fun x => s.val⁻¹ • x) ⁻¹' tsupport ⇑g := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_const_smul _))
  intro x hx
  refine subset_closure ?_
  change g (s.val⁻¹ • x) ≠ 0
  exact fun he => hx (show s.val^(Δ-3) * g (s.val⁻¹ • x) = 0 by rw [he,mul_zero])

theorem scaled_active {X : Pulse} (ha : Active X.pair) (Δ d : ℝ) (s : Spacing) :
    Active (X.scale Δ d s).pair := by
  refine ⟨X.scaled Δ d s ha.admissible,Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    exact Set.disjoint_left.mp ha.disjoint (leg_support Δ s _ hx) (leg_support Δ s _ hy)
  obtain ⟨u,hu⟩ := ha.positive
  refine ⟨s.val • u,?_⟩
  change 0 < s.val^(Δ-3) * X.pair.1 (s.val⁻¹ • (s.val • u 0)) *
    (s.val^(Δ-3) * X.pair.2 (s.val⁻¹ • (s.val • u 1)))
  rw [inv_smul_smul₀ s.property.ne',inv_smul_smul₀ s.property.ne',mul_mul_mul_comm]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos s.property _) (Real.rpow_pos_of_pos s.property _)) hu

theorem windows_far {X : Pulse} (ha : Active X.pair) (hx : X.pair.Inside)
    (ho : X.pair.1 0 = 0 ∧ X.pair.2 0 = 0) (Δ d : ℝ) (m : ℕ) :
    Windows (magnify Δ d (X.chain Δ d m)).pair X.pair := by
  refine ⟨scaled_active (shifted_active (scaled_active ha Δ d (mesh m))) Δ (-d) _,
    ?_,ha,hx,ho⟩
  intro x hm
  let z := (16:ℝ)⁻¹ • x - -centerPoint
  have hp : 1 ≤ ‖centerPoint‖ := by
    simpa [centerPoint,endSite] using norm_le_pi_norm centerPoint 1
  have hz : 1/2 ≤ ‖z‖ := by
    have hh := norm_le_norm_sub_add (-centerPoint) ((16:ℝ)⁻¹ • x)
    rw [norm_sub_rev,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 16⁻¹)] at hh
    change 1/2 ≤ ‖(16:ℝ)⁻¹ • x - -centerPoint‖
    linarith only [hp,hm,hh]
  have hs : 1 ≤ (mesh m).val⁻¹ :=
    one_le_inv₀ (mesh m).property |>.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hn : 1/16 < ‖(mesh m).val⁻¹ • z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mesh m).property.le)]
    exact lt_of_lt_of_le (by linarith only [hz]) (le_mul_of_one_le_left (norm_nonneg _) hs)
  obtain ⟨h₁,h₂⟩ := hx _ hn
  change (16:ℝ)^(Δ-3) * ((mesh m).val^(Δ-3) * X.pair.1 ((mesh m).val⁻¹ • z)) = 0 ∧
    (16:ℝ)^(Δ-3) * ((mesh m).val^(Δ-3) * X.pair.2 ((mesh m).val⁻¹ • z)) = 0
  simp only [h₁,h₂,mul_zero,and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
