module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Response

/-! The mixed pairing is a quarter of a connected spin expectation on every graph up to the deficit of one chain behind a ring, which vanishes at a quiet site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed Prediction Projection
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal Topology ComplexConjugate
variable {P ι : Type} {U : Ultrafilter ι}

namespace Place
variable (B : Place P) (x : B.I) {a ψ b : B.I → ℝ}

/-- The connected expectation of two spins at x against a mark and two windows. -/
def linked (a ψ b : B.I → ℝ) : ℝ :=
  B.spin (fun z => conj (B.here x z)^2 * (planar a 1 z * (charge ψ z * conj (planar b 1 z)))) -
    B.spin (fun z => conj (B.here x z)^2 * charge ψ z) *
      B.spin (fun z => planar a 1 z * conj (planar b 1 z))

/-- On every graph the connected expectation differs from the mixed pairing by the deficit of one
chain behind the ring. -/
theorem linked_eq (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) :
    B.double x * (B.linked x a ψ b/4) = B.legArm x a ψ b -
      B.double x * nu B.graph (act (ring B.graph x ψ) (gap B.graph a ψ b 1 0))/2 := by
  let g := B.graph
  let L := mix g (spot x) a
  let M := arm g (spot x) ψ b
  let K := ring g x ψ
  have hZ := measurable_Z g
  have hMZ : Measurable (act M (Z g)) := measurable_act _ hZ
  have hC : Measurable (chains g a ψ b 1 0) := measurable_chains ..
  have fin {k : Kernel B.I} (hk : Tame g k) : act k (Z g) 1 / Z g 1 ≠ ∞ := by
    obtain ⟨d,hd,hh⟩ := hk
    exact hh.top hd
  have hK := tame_ring g x ψ
  have hLM := (tame_mix g (spot_nonneg x) ha).cat (tame_arm g (ψ := ψ) (spot_nonneg x) hb)
  have t₁ : act L (act M (Z g)) 1 / Z g 1 ≠ ∞ := by
    have := fin hLM
    rwa [act_cat _ _ hZ] at this
  have t₂ : act K (chains g a ψ b 1 0) 1 / Z g 1 ≠ ∞ := by
    have := fin (hK.cat (tame_mix g hb ha))
    rwa [act_cat _ _ hZ] at this
  have hz₁ ⦃r : B.I → ℝ⦄ (hr : 0 ≤ r) : zeroth g a ψ b 1 1 0 r = chains g a ψ b 1 0 r := by
    have := zeroth_eq g a ψ b 1 0 1 rfl hr
    simpa using this
  have s₁ : second g a ψ b 1 1 1 x 1 = (4:ℕ) * act L (act M (Z g)) 1 +
      (2:ℕ) * act K (chains g a ψ b 1 0) 1 := by
    have h₁ : act L (first g a ψ b 0 1 1 x) 1 = 2 * act L (act M (Z g)) 1 := by
      rw [← act_scale _ hMZ]
      refine Marks.congr _ zero_le_one fun r hr _ => ?_
      rw [first_eq g a ψ b 0 1 1 x hr,show (1:ℕ)-1 = 0 from rfl,zero_word]
      simp [M,g]
    have h₂ : act M (first g a ψ b 1 0 0 x) 1 = act L (act M (Z g)) 1 := by
      rw [act_comm L M hZ]
      refine Marks.congr _ zero_le_one fun r hr _ => ?_
      rw [first_eq g a ψ b 1 0 0 x hr,show (1:ℕ)-1 = 0 from rfl,zero_word]
      simp [L,g]
    have h₃ : act K (zeroth g a ψ b 1 1 0) 1 = act K (chains g a ψ b 1 0) 1 :=
      Marks.congr _ zero_le_one fun r hr _ => hz₁ hr
    rw [second_eq g a ψ b 1 1 1 x zero_le_one,show (1:ℕ)-1 = 0 from rfl,h₁,h₂,h₃]
    push_cast
    ring
  have s₂ : second g 0 ψ 0 0 0 1 x 1 = (2:ℕ) * act K (Z g) 1 := by
    rw [second_eq g 0 ψ 0 0 0 1 x zero_le_one,show (1:ℕ)-1 = 0 from rfl,zero_word]
    simp [K,g]
  have r₁ : B.spin (fun z => conj (B.here x z)^2 *
      (planar a 1 z * (charge ψ z * conj (planar b 1 z)))) =
        4 * nu g (act L (act M (Z g))) + 2 * nu g (act K (chains g a ψ b 1 0)) := by
    have h := B.spin_word x ha hψ hb 1 1 1 2
    simp only [pow_one] at h
    rw [h,legsAt_two]
    change (second g a ψ b 1 1 1 x 1 / Z g 1).toReal = _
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
  have r₃ : B.spin (fun z => planar a 1 z * conj (planar b 1 z)) = nu g (chains g a ψ b 1 0) := by
    have h := B.spin_word x ha hψ hb 1 1 0 0
    simp only [pow_one,pow_zero,one_mul] at h
    rw [h]
    exact congrArg ENNReal.toReal (congrArg (· / _) (hz₁ zero_le_one))
  have hs : nu g (act K (chains g a ψ b 1 0)) + nu g (act K (gap g a ψ b 1 0)) =
      nu g (chains g a ψ b 1 0) * nu g (act K (Z g)) := split_gap hK a ψ b 1 0
  rw [linked,r₁,r₂,r₃,← legArm_eq ha hψ hb]
  change _ = B.double x * nu g (act L (act M (Z g))) -
    B.double x * nu g (act K (gap g a ψ b 1 0))/2
  linear_combination ((B.double x)/2) * hs
end Place

variable {A : ι → Place P} {C : P → ℝ} {D : ℝ} {x : ∀ i, (A i).I} {N : Numbers P}

/-- At a quiet site the mixed pairing is the limit of a quarter of the connected expectation. -/
theorem Regular.linked_limit (hA : Regular A C D U) (hx : Quiet A U x) (h : Attains A U x N)
    (p : P) (k : ℕ) (q : P) : Tendsto (fun i => (A i).double (x i) *
      ((A i).linked (x i) ((A i).leg p) ((A i).mark k) ((A i).leg q)/4)) U (𝓝 (N.cross p k q)) := by
  obtain ⟨n,c,hw⟩ := hA.within {p} {q} {k} (t := 1) (t' := 1) (s := 1) zero_le_one zero_le_one
    zero_le_one
  have hc {K I : Type} (a : K → I → ℝ) (j : K) : comb {j} 1 a = a j := by simp [comb]
  simp only [hc] at hw
  have he := Within.transfer (fun i => (A i).double_nonneg (x i)) (fun i => hw.ring_within i (x i))
    hw 1 0 (hx.ring n 1 0)
  have hh := (h.cross p k q).sub (he.div_const 2)
  rw [zero_div,sub_zero] at hh
  exact hh.congr fun i => ((A i).linked_eq (x i) ((A i).leg_nonneg p) ((A i).mark_nonneg k)
    ((A i).leg_nonneg q)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
