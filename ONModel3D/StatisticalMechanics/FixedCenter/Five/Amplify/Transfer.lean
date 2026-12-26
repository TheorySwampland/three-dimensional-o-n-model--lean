module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Segment

/-! Transfer along the straight segment with a fixed exceptional set.
After removing the two short intervals at the ends only the masked velocity,
the doubled pressure, and the bounded near-face difference remain.
This is the final step of centerstep/transfer.md before averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory Finset
open Transport (point)
open Moderate.Exchange (tableGain)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D b h M L η : ℝ} {d : V → ℝ} {z : (V → ℝ) × (V → ℝ)} {c : ℝ → ℝ}
local notation "P" => ((V → ℝ) × (V → ℝ))

theorem middle_decrease (hn : Network u v J D) (hd : Split.Box d) (t : E → ℝ)
    (hb : 0 < b) (hh : h ≤ b) (hc : ∀ a ∈ Set.Icc 0 h, deriv c a = a) (hM : 0 < M)
    (hL : 0 ≤ L) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    (hη : η ∈ Set.Icc (0:ℝ) (1 / 2)) :
    A u v J t d (bad h z) (point η z) - A u v J t d (bad h z) (point (1-η) z) ≤
      (∫ s in Set.Icc η (1-η), via u v J t b d h c s z) +
        M⁻¹ * ((∫ s in Set.Icc η (1-η), price u v J (fun e => 2*t e) d L (point s z)) +
          L * (bad h z).card) + (M⁻¹ * Angular.price D (2*M)) * edge b d z := by
  let X (s : ℝ) := via u v J t b d h c s z
  let Y (s : ℝ) := price u v J (fun e => 2*t e) d L (point s z)
  let R := M⁻¹ * (L * (bad h z).card) + (M⁻¹ * Angular.price D (2*M)) * edge b d z
  have hR : 0 ≤ R := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hM.le) (Angular.price_nonneg _ _))
      (edge_nonneg b d ho))
  have h1 : 1-η ≤ 1 := sub_le_self 1 hη.1
  have h2 : η ≤ 1-η := by linarith only [hη.2]
  have hx : Continuous X := continuous_via_time hn _ _ _ _ _ _
  have hy : Continuous Y := (continuous_price hn _ _ _).comp (continuous_point_time z)
  have hc' : Continuous (fun s => X s + M⁻¹ * Y s + R) :=
    (hx.add (hy.const_mul _)).add continuous_const
  rw [decrease hn t _ hz hη.1 h1 h2]
  refine (setIntegral_mono_on (continuous_drop_time hn t d (bad h z) z).continuousOn.integrableOn_Icc
    hc'.continuousOn.integrableOn_Icc measurableSet_Icc (fun s hs => ?_)).trans ?_
  · have q := drop_le hn hd t hb hh hc hM L hz ho (Set.Icc_subset_Icc hη.1 h1 hs)
    unfold budget at q
    unfold X Y R
    linarith only [q]
  · have hi : IntegrableOn X (Set.Icc η (1-η)) := hx.continuousOn.integrableOn_Icc
    have hj : IntegrableOn Y (Set.Icc η (1-η)) := hy.continuousOn.integrableOn_Icc
    have hij : IntegrableOn (fun x => X x + M⁻¹ * Y x) (Set.Icc η (1-η)) :=
      hi.add (hj.const_mul _)
    rw [integral_add hij continuousOn_const.integrableOn_Icc,
      integral_add hi (hj.const_mul _), integral_const_mul, setIntegral_const,
      Real.volume_real_Icc_of_le h2, smul_eq_mul]
    have hr := mul_le_of_le_one_left hR (by linarith only [hη.1] : 1-η-η ≤ 1)
    refine (add_le_add le_rfl hr).trans_eq ?_
    unfold X Y R
    ring

/-- Pointwise inequality for the two endpoints. The same estimate holds
for the regular truncated cost by taking h as its truncation threshold. -/
theorem transfer (hn : Network u v J D) (hd : Split.Box d) (ht : ∀ e, |t e| ≤ 1/2)
    (hb : 0 < b) (hh : h ≤ b) (hc : ∀ a ∈ Set.Icc 0 h, deriv c a = a) (hM : 0 < M)
    (hL : 0 ≤ L) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    (hη : η ∈ Set.Icc (0:ℝ) (1/2)) :
    tableGain u v J t z.1 ≤ tableGain u v J t (raised (bad h z) d z.2) +
      D ^ 2 / 2 * (bad h z).card + 2 * η * endpoint D * Fintype.card V +
      (∫ s in Set.Icc η (1-η), via u v J t b d h c s z) +
      M⁻¹ * ((∫ s in Set.Icc η (1-η), price u v J (fun e => 2*t e) d L (point s z)) +
        L * (bad h z).card) + (M⁻¹ * Angular.price D (2*M)) * edge b d z := by
  have h1 : η ≤ 1 := by linarith only [hη.2]
  have hleft := endpoint_decrease hn hd ht h hz ho le_rfl h1 hη.1
  have hright := endpoint_decrease hn hd ht h hz ho (sub_nonneg.mpr h1)
    le_rfl (sub_le_self 1 hη.1)
  have h0 : point 0 z = z.1 := by simp [point]
  have h1' : point 1 z = z.2 := by simp [point]
  rw [h0] at hleft
  rw [h1'] at hright
  linarith only [gain_le_A hn t (bad h z) hz.1, A_le_gain hn hd t (bad h z) hz.2, hleft,
    hright, middle_decrease hn hd t hb hh hc hM hL hz ho hη]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
