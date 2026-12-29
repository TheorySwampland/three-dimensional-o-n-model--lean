module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Volume.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Weight

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate the unnormalized avoidance mass with the finite
number of endpoint pairs in the physical box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial axial_pos twoPoint_pos)
open Equator.Window.Bridge (miss miss_bounds)

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem volume (hν : IsFreeBoundaryState betaChi ν) :
    ∃ κ > (0:ℝ), ∀ β ∈ Set.Ioo (0:ℝ) 1, ∃ K > (0:ℝ),
      ∀ B s h : ℕ, 1 ≤ B → 1 ≤ s → 1 ≤ h → ∀ {U V : Finset Site} {o p : Site},
        U ⊆ move o (box (B*s)) → V ⊆ move o (box (B*s)) →
        (∀ x ∈ U, 0 < x 0) → (∀ y ∈ V, y 0 < 0) →
        (∀ x ∈ U, ∀ y ∈ V, (s:ℝ) ≤ ‖y-x‖) →
        ∀ᶠ M : ℕ in atTop, ∀ᶠ Λ : Finset Site in atTop,
          (∑ x ∈ U, ∑ y ∈ V, (twoPoint ν (y-x) * miss ν (record p h (box M)) x y Λ)^β) ≤
            K*(B:ℝ)^6*(s:ℝ)^6*(axial ν s)^β*((h:ℝ)/s)^((2+κ)*β) := by
  obtain ⟨κ,hκ,A,hA,hmass⟩ := volume_mass hν
  refine ⟨κ,hκ,fun β hβ => ?_⟩
  let K := (729:ℝ)^(1-β)*A^β
  refine ⟨K,by unfold K; positivity,?_⟩
  intro B s h hB hs hh U V o p hU hV hu hv hsep
  let r := B*s
  have hsr : s ≤ r := Nat.le_mul_of_pos_left s (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hr : (1:ℝ) ≤ r := Nat.one_le_cast.mpr (hs.trans hsr)
  let N := (r:ℝ)^6
  let T := (h:ℝ)/s
  have hN : 0 < N := by unfold N; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hax : 0 < axial ν s := axial_pos hν s
  have hsize {W : Finset Site} (hW : W ⊆ move o (box r)) :
      (W.card:ℝ) ≤ (3*(r:ℝ))^3 := by
    have hc : W.card ≤ (2*r+1)^3 := by
      simpa only [move,card_map,box_card] using card_le_card hW
    refine (Nat.cast_le.mpr hc).trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) _
  have hcard : ((U ×ˢ V).card:ℝ) ≤ 729*N := by
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul (hsize hU) (hsize hV) (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by unfold N; ring)
  filter_upwards [hmass r s h hs hsr hh hU hV hu hv hsep] with M hM
  filter_upwards [hM] with Λ hΛ
  let F (xy : Site × Site) := twoPoint ν (xy.2-xy.1) * miss ν (record p h (box M)) xy.1 xy.2 Λ
  have hF (xy : Site × Site) : 0 ≤ F xy :=
    mul_nonneg (twoPoint_pos hν _).le (miss_bounds hν _ _ _ _).1
  have hj := Thermal.Bond.Single.Germ.weighted_power (δ := 1-β)
    (U ×ˢ V) (fun _ => 1) F (fun _ _ => zero_le_one) (fun xy _ => hF xy)
    (sub_pos.mpr hβ.2) (by linarith only [hβ.1])
  simp only [show 1-(1-β)=β by ring,one_mul,sum_const,nsmul_eq_mul,mul_one,F,sum_product] at hj
  have hn : 0 ≤ ∑ x ∈ U, ∑ y ∈ V, F (x,y) := sum_nonneg fun x _ => sum_nonneg fun y _ => hF (x,y)
  refine hj.trans ?_
  calc
    _ ≤ (729*N)^(1-β)*(A*N*axial ν s*T^(2+κ))^β :=
      mul_le_mul
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (sub_nonneg.mpr hβ.2.le))
        (Real.rpow_le_rpow hn hΛ hβ.1.le) (Real.rpow_nonneg hn _) (Real.rpow_nonneg (by positivity) _)
    _ = K*N*(axial ν s)^β*T^((2+κ)*β) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 729) hN.le,
        Real.mul_rpow (mul_nonneg (mul_nonneg hA.le hN.le) hax.le) (Real.rpow_nonneg hT _),
        Real.mul_rpow (mul_nonneg hA.le hN.le) hax.le,
        Real.mul_rpow hA.le hN.le,← Real.rpow_mul hT]
      have hpow : N^(1-β)*N^β = N := by rw [← Real.rpow_add hN,sub_add_cancel,Real.rpow_one]
      calc
        _ = K*(N^(1-β)*N^β)*(axial ν s)^β*T^((2+κ)*β) := by unfold K; ring
        _ = _ := by rw [hpow]
    _ = _ := by dsimp only [N,r,T]; push_cast; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
