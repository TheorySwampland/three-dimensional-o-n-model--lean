module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Principal
public import Mathlib.Analysis.Analytic.Constructions

/-! Recenter at any point of the real fiber. Coordinates nonzero at
that point enter the unit, so the total degree does not increase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {α : ι →₀ ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def Factored (g : (ι → ℝ) → H) (α : ι →₀ ℕ) (a : ι → ℝ) : Prop :=
  ∃ b, ContinuousAt b a ∧ b a ≠ 0 ∧ g =ᶠ[𝓝 a] fun z => mono α z • b z

theorem Factored.centered {g : (ι → ℝ) → H} {a : ι → ℝ}
    (h : Factored g α a) (ha : g a = 0) :
    ∃ β : ι →₀ ℕ, β ≠ 0 ∧ β.degree ≤ α.degree ∧
      Factored (fun z => g (a + z)) β 0 := by
  classical
  obtain ⟨b, hb, hn, he⟩ := h
  let β := α.filter (fun i => a i = 0)
  let u (z : ι → ℝ) := ∏ i, if a i = 0 then (1 : ℝ) else (a i + z i) ^ α i
  have hu : Continuous u := by
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases hi : a i = 0
    · simp only [hi]
      exact continuous_const
    simp only [ite_eq_right hi]
    exact (continuous_const.add (continuous_apply i)).pow _
  have hp : u 0 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi : a i = 0
    · rw [ite_eq_left hi]
      exact one_ne_zero
    rw [ite_eq_right hi, Pi.zero_apply, add_zero]
    exact pow_ne_zero _ hi
  have hmono (z : ι → ℝ) : mono α (a+z) = mono β z * u z := by
    unfold mono u
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : a i = 0 <;> simp [β, hi]
  have hd : β.degree ≤ α.degree := by
    apply Finsupp.degree_mono
    intro i
    by_cases hi : a i = 0 <;> simp [β, hi]
  have hz : Tendsto (fun z : ι → ℝ => a + z) (𝓝 0) (𝓝 a) := by
    have hc : Continuous (fun z : ι → ℝ => a + z) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : ι → ℝ)
  have hu₀ : u 0 • b (a + 0) ≠ 0 := by
    rw [add_zero]
    exact smul_ne_zero hp hn
  have hf : (fun z => g (a+z)) =ᶠ[𝓝 0] fun z => mono β z • (u z • b (a+z)) := by
    filter_upwards [hz.eventually he] with z h
    rw [h, hmono, mul_smul]
  refine ⟨β, ?_, hd, fun z => u z • b (a+z),
    hu.continuousAt.smul (hb.comp_of_eq (continuousAt_const.add continuousAt_id)
      (add_zero a)), hu₀, hf⟩
  intro hβ
  apply hu₀
  have h₀ := hf.self_of_nhds
  change g (a + 0) = mono β 0 • (u 0 • b (a + 0)) at h₀
  rw [hβ, show mono (0 : ι →₀ ℕ) 0 = 1 by simp [mono], one_smul] at h₀
  exact h₀.symm.trans (by rw [add_zero, ha])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
