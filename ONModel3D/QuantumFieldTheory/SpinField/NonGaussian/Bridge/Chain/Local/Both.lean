module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Conclusion

/-! The pairing of two arms at a site is a sixteenth of a connected spin expectation, up to the deficit of one marked chain behind a ring. This deficit vanishes at quiet sites and in the average over all sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Signed Prediction Projection Site
open Site.Place (zero_word armArm_eq)
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal Topology ComplexConjugate
variable {P ι : Type} {U : Ultrafilter ι}

section Graph
variable (B : Place P) (x : B.I) {ψ b : B.I → ℝ}

/-- The connected expectation of two spins at x against two marks and two windows. -/
def linkedArms (ψ b : B.I → ℝ) : ℝ :=
  B.spin (fun z => conj (B.here x z)^2 * (charge ψ z^2 * conj (planar b 1 z)^2)) -
    2 * (B.spin (fun z => conj (B.here x z)^2 * charge ψ z) *
      B.spin (fun z => charge ψ z * conj (planar b 1 z)^2))

/-- The connected expectation and the pairing of two arms differ by a deficit behind the ring. -/
theorem linkedArms_eq (hψ : 0 ≤ ψ) (hb : 0 ≤ b) :
    B.double x * (linkedArms B x ψ b/16) = B.armArm x ψ b ψ b -
      B.double x * nu B.graph (act (ring B.graph x ψ) (gap B.graph 0 ψ b 0 1))/2 := by
  let g := B.graph
  let M := arm g (spot x) ψ b
  let K := ring g x ψ
  have hZ := measurable_Z g
  have hMZ : Measurable (act M (Z g)) := measurable_act _ hZ
  have hC : Measurable (chains g 0 ψ b 0 1) := measurable_chains ..
  have fin {k : Kernel B.I} (hk : Tame g k) : act k (Z g) 1 / Z g 1 ≠ ∞ := by
    obtain ⟨d,hd,hh⟩ := hk
    exact hh.top hd
  have hK := tame_ring g x ψ
  have hM := tame_arm g (ψ := ψ) (spot_nonneg x) hb
  have t₁ : act M (act M (Z g)) 1 / Z g 1 ≠ ∞ := by
    have := fin (hM.cat hM)
    rwa [act_cat _ _ hZ] at this
  have t₂ : act K (chains g 0 ψ b 0 1) 1 / Z g 1 ≠ ∞ := by
    have := fin (hK.cat (tame_arm g (ψ := ψ) hb hb))
    rwa [act_cat _ _ hZ] at this
  have hz₁ ⦃r : B.I → ℝ⦄ (hr : 0 ≤ r) : zeroth g 0 ψ b 0 2 1 r = 2 * chains g 0 ψ b 0 1 r := by
    have := zeroth_eq g 0 ψ b 0 1 2 rfl hr
    simpa using this
  have s₁ : second g 0 ψ b 0 2 2 x 1 = (16:ℕ) * act M (act M (Z g)) 1 +
      (8:ℕ) * act K (chains g 0 ψ b 0 1) 1 := by
    have h₂ : act M (first g 0 ψ b 0 1 1 x) 1 = 2 * act M (act M (Z g)) 1 := by
      rw [← act_scale _ hMZ]
      refine Marks.congr _ zero_le_one fun r hr _ => ?_
      rw [first_eq g 0 ψ b 0 1 1 x hr,show (1:ℕ)-1 = 0 from rfl,zero_word]
      simp [M,g]
    have h₃ : act K (zeroth g 0 ψ b 0 2 1) 1 = 2 * act K (chains g 0 ψ b 0 1) 1 := by
      rw [← act_scale _ hC]
      exact Marks.congr _ zero_le_one fun r hr _ => hz₁ hr
    rw [second_eq g 0 ψ b 0 2 2 x zero_le_one,show (2:ℕ)-1 = 1 from rfl,h₂,h₃]
    push_cast
    ring
  have s₂ : second g 0 ψ 0 0 0 1 x 1 = (2:ℕ) * act K (Z g) 1 := by
    rw [second_eq g 0 ψ 0 0 0 1 x zero_le_one,show (1:ℕ)-1 = 0 from rfl,zero_word]
    simp [K,g]
  have r₁ : B.spin (fun z => conj (B.here x z)^2 * (charge ψ z^2 * conj (planar b 1 z)^2)) =
        16 * nu g (act M (act M (Z g))) + 8 * nu g (act K (chains g 0 ψ b 0 1)) := by
    have h := B.spin_word x (a := 0) le_rfl hψ hb 0 2 2 2
    simp only [pow_zero,one_mul] at h
    rw [h,legsAt_two]
    change (second g 0 ψ b 0 2 2 x 1 / Z g 1).toReal = _
    rw [s₁,ENNReal.add_div,mul_div_assoc,mul_div_assoc,ENNReal.toReal_add
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) t₁)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) t₂),ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_natCast,ENNReal.toReal_natCast]
    norm_num [nu]
  have r₂ : B.spin (fun z => conj (B.here x z)^2 * charge ψ z) = 2 * nu g (act K (Z g)) := by
    have h := B.spin_word x (a := 0) (b := 0) le_rfl hψ le_rfl 0 0 1 2
    simp only [pow_one,pow_zero,one_mul,mul_one] at h
    rw [h,legsAt_two]
    exact nu_scale 2 s₂
  have r₃ : B.spin (fun z => charge ψ z * conj (planar b 1 z)^2) = 2 * nu g (chains g 0 ψ b 0 1) := by
    have h := B.spin_word x (a := 0) le_rfl hψ hb 0 2 1 0
    simp only [pow_one,pow_zero,one_mul] at h
    rw [h]
    exact nu_scale 2 (hz₁ zero_le_one)
  have hs : nu g (act K (chains g 0 ψ b 0 1)) + nu g (act K (gap g 0 ψ b 0 1)) =
      nu g (chains g 0 ψ b 0 1) * nu g (act K (Z g)) := split_gap hK 0 ψ b 0 1
  rw [linkedArms,r₁,r₂,r₃,← armArm_eq hψ hb hψ hb]
  change _ = B.double x * nu g (act M (act M (Z g))) -
    B.double x * nu g (act K (gap g 0 ψ b 0 1))/2
  linear_combination ((B.double x)/2) * hs
end Graph

variable {A : ι → Place P} {C : P → ℝ} {D : ℝ}

/-- All deficits behind a ring vanish in the average over the sites. -/
theorem ring_average (h : Site.Regular A C D U) (n α m : ℕ) :
    Tendsto (fun i => ∑ x, (A i).odds x * (A i).orbit n ((A i).dip n α m) x) U (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.fade_rings n (α+m) m) (fun _ => zero_le) fun i => (A i).orbit_dip n α m

/-- The deficit of windows below the base windows behind a ring vanishes in the average. -/
theorem loss_average (h : Site.Regular A C D U) {n : ℕ} {c : ℝ} {a ψ b : ∀ i, (A i).I → ℝ}
    (hw : Site.Within A n c a ψ b) (α m : ℕ) : Tendsto (fun i => ∑ x, (A i).weight x*((A i).double x*
      nu (A i).graph (act (ring (A i).graph x (ψ i)) (gap (A i).graph (a i) (ψ i) (b i) α m)))) U (𝓝 0) := by
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c^1 * ENNReal.ofReal c^(2*α+3*m))
    (ring_average h n α m) (.inr (by finiteness))
  rw [mul_zero] at hz
  have hr := Site.Within.real_limit (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun i => ∑ x, (A i).odds x*(ENNReal.ofReal ((A i).double x)*(act (ring (A i).graph x (ψ i))
      (gap (A i).graph (a i) (ψ i) (b i) α m) 1/Z (A i).graph 1))) tendsto_const_nhds hz (fun _ => zero_le)
        fun i => ?_)
  · refine hr.congr fun i => ?_
    have fin (x : (A i).I) : act (ring (A i).graph x (ψ i)) (gap (A i).graph (a i) (ψ i) (b i) α m) 1/
        Z (A i).graph 1 ≠ ∞ := by
      obtain ⟨d,hd,hk⟩ := tame_ring (A i).graph x (ψ i)
      have hb : Below (A i).graph (gap (A i).graph (a i) (ψ i) (b i) α m)
          (chains (A i).graph (a i) (ψ i) (b i) α m 1/Z (A i).graph 1) := fun r hr hu =>
        (le_add_self.trans_eq (chains_gap (A i).graph hr hu))
      exact (hk.act hb).top (ENNReal.mul_ne_top (ENNReal.div_ne_top (chains_top _ _ _ _ _ _) (Z_pos _ _).ne') hd)
    simp only [Site.Place.odds]
    rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin x))]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ((A i).weight_nonneg x),
        ENNReal.toReal_ofReal ((A i).double_nonneg x)]
      rfl
  · beta_reduce
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hm := measurable_gap (A i).graph (A i).w ((A i).marks n) (A i).w α m
    have h₁ := hw.ring_within i x (measurable_gap (A i).graph (a i) (ψ i) (b i) α m) (hm.const_mul _)
      zero_le_one fun r _ _ => hw.gap_le α m i r
    rw [act_scale _ hm,← mul_assoc] at h₁
    refine (mul_le_mul_right (mul_le_mul_right (ENNReal.div_le_div_right h₁ _) _) _).trans_eq ?_
    rw [Site.Place.orbit,mul_div_assoc,mul_left_comm (ENNReal.ofReal ((A i).double x)),mul_left_comm ((A i).odds x)]
    rfl

/-- The average of the pairing of two arms is the average of the connected expectation. -/
theorem arms_average (h : Site.Regular A C D U) {n : ℕ} {c : ℝ} {ψ b : ∀ i, (A i).I → ℝ}
    (hw : Site.Within A n c (fun _ => 0) ψ b) : Tendsto (fun i => ∑ x, (A i).weight x*
      ((A i).armArm x (ψ i) (b i) (ψ i) (b i)-(A i).double x*(linkedArms (A i) x (ψ i) (b i)/16))) U (𝓝 0) := by
  have := (loss_average h hw 0 1).div_const 2
  rw [zero_div] at this
  refine this.congr fun i => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by
    rw [linkedArms_eq (A i) x (hw.ψ_nonneg i) (hw.b_nonneg i)]; ring

/-- The average of the mixed pairing is the average of the connected expectation. -/
theorem cross_average (h : Site.Regular A C D U) {n : ℕ} {c : ℝ} {a ψ b : ∀ i, (A i).I → ℝ}
    (hw : Site.Within A n c a ψ b) : Tendsto (fun i => ∑ x, (A i).weight x*
      ((A i).legArm x (a i) (ψ i) (b i)-(A i).double x*((A i).linked x (a i) (ψ i) (b i)/4))) U (𝓝 0) := by
  have := (loss_average h hw 1 0).div_const 2
  rw [zero_div] at this
  refine this.congr fun i => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by
    rw [(A i).linked_eq x (hw.a_nonneg i) (hw.ψ_nonneg i) (hw.b_nonneg i)]; ring

/-- At quiet sites the pairing of two arms is the connected expectation. -/
theorem arms_quiet {n : ℕ} {c : ℝ} {ψ b : ∀ i, (A i).I → ℝ} {x : ∀ i, (A i).I}
    (hx : Site.Quiet A U x) (hw : Site.Within A n c (fun _ => 0) ψ b) : Tendsto (fun i =>
      (A i).armArm (x i) (ψ i) (b i) (ψ i) (b i)-(A i).double (x i)*(linkedArms (A i) (x i) (ψ i) (b i)/16))
        U (𝓝 0) := by
  have := (Site.Within.transfer (fun i => (A i).double_nonneg (x i)) (fun i => hw.ring_within i (x i))
    hw 0 1 (hx.ring n 0 1)).div_const 2
  rw [zero_div] at this
  exact this.congr fun i => by
    rw [linkedArms_eq (A i) (x i) (hw.ψ_nonneg i) (hw.b_nonneg i)]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
