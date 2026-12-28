module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Series

/-! A strict spectral cutoff. The term at the endpoint, when present,
is included in the remainder. Each coefficient belongs to its exact
dilation eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a L r : ℝ} {u : ℝ → Space G Δ}

namespace Modes

theorem power_le (b : Modes G Δ (a+L)) (hL : 0 ≤ L) {d : ℝ}
    (hd : d ∈ b.powers a) : d ≤ L := by
  rcases Finset.mem_insert.mp hd with rfl | he
  · exact hL
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact max_le hL (sub_le_iff_le_add'.mpr (b.range i).2)

theorem term_mode (b : Modes G Δ p) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hu : Propagates G Δ a r u) (d : ℝ) :
    Mode G Δ (a + d) (b.term a r (u r) d) := by
  intro t ht
  rw [term, map_smul, map_sum, smul_comm (t ^ (a + d))]
  apply congrArg (fun x : Space G Δ => (r ^ d)⁻¹ • x)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd := (Finset.mem_filter.mp hi).2
  rw [b.component_flow ht]
  rcases lt_or_ge (b.degree i) a with he | he
  · rw [component, hu.below hc hb (b.law i) he, zero_smul, smul_zero, smul_zero]
  rw [← hd, power, max_eq_right (sub_nonneg.mpr he), add_sub_cancel]

theorem strict (b : Modes G Δ (a + L)) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hp : 0 ≤ a + L) (hu : Propagates G Δ a r u)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ r) :
    ‖u h - ∑ d ∈ (b.powers a).erase L, h ^ d • b.term a r (u r) d‖ ≤
      h ^ L * (‖u r‖ / r ^ L + ‖b.term a r (u r) L‖) := by
  have he := b.expansion hc hb hp hu hh hh'
  rw [add_sub_cancel_left, Real.div_rpow hh.le hu.positive.le, div_mul_eq_mul_div,
    mul_div_assoc] at he
  rw [mul_add]
  by_cases hm : L ∈ b.powers a
  · rw [← Finset.sum_erase_add _ _ hm] at he
    rw [show u h - ∑ d ∈ (b.powers a).erase L, h ^ d • b.term a r (u r) d =
      (u h - ((∑ d ∈ (b.powers a).erase L, h ^ d • b.term a r (u r) d) +
        h ^ L • b.term a r (u r) L)) + h ^ L • b.term a r (u r) L by abel]
    exact (norm_add_le _ _).trans (add_le_add he (le_of_eq (norm_smul_of_nonneg
      (Real.rpow_nonneg hh.le _) _)))
  rw [Finset.erase_eq_of_notMem hm]
  exact he.trans (le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg hh.le _) (norm_nonneg _)))

end Modes

theorem strict_powers (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (a : ℝ) (hL : 0 < L) (hp : 0 ≤ a + L)
    (hf : FiniteDimensional ℝ (Band G Δ (a + L))) :
    ∃ s : Finset ℝ, 0 ∈ s ∧ (∀ d ∈ s, d ∈ Set.Ico 0 L) ∧
      ∀ {r : ℝ} {u : ℝ → Space G Δ}, Propagates G Δ a r u →
        ∃ (v : ℝ → Space G Δ) (C : ℝ), (∀ d, Mode G Δ (a + d) (v d)) ∧
          ∀ h : ℝ, 0 < h → h ≤ r →
            ‖u h - ∑ d ∈ s, h ^ d • v d‖ ≤ h ^ L * C := by
  let b := modes hc hb hf
  refine ⟨(b.powers a).erase L, Finset.mem_erase.mpr ⟨hL.ne, b.zero_mem _⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
    exact ⟨b.nonneg hd, (b.power_le hL.le hd).lt_of_ne hne⟩
  intro r u hu
  exact ⟨b.term a r (u r), _, b.term_mode hc hb hu, fun _ hh hh' =>
    b.strict hc hb hp hu hh hh'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
