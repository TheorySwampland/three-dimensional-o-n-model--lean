module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Row

/-!
# Simultaneous selection of lattice widths

The selected widths diverge in lattice steps and vanish in physical
units. One shell estimate holds for every compact range of observation
radii. Additional finite requirements can be enforced on the same mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor


structure Schedule (Δ B : ℝ) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (R : ℕ → ℕ+) (C : ℝ) : Prop where
  positive : 0 < C
  large : Tendsto R atTop atTop
  small : Tendsto (fun k => (a k).val * (R k).val) atTop (𝓝 0)
  normalized : Tendsto (fun k => ratio Δ z (a k) (R k)) atTop (𝓝 1)
  bound : ∀ L : ℝ, ∀ᶠ k in atTop, ∀ p : ℕ, 16 * (R k).val ≤ p → (a k).val * p ≤ L →
    ∀ A : Tensor, UnitTest A →
      ((a k).val * p)^3 * prediction (physical Δ B z (a k) (R k) A) p ≤ C

variable {a : ℕ → Spacing} {R : ℕ → ℕ+} {C : ℝ} {m : ℕ → ℕ}

theorem schedule_of_rows (hc : 0 < C) (hm : Tendsto m atTop atTop)
    (hr : ∀ᶠ k in atTop, Row Δ B z C (m k) (a k) (R k)) :
    Schedule Δ B z a R C := by
  have hs := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm
  refine ⟨hc, tendsto_atTop.mpr (fun r => ?_), ?_, ?_, fun L => ?_⟩
  · filter_upwards [hm.eventually_ge_atTop r.val, hr] with k hk hR
    exact (hk.trans (Nat.le_succ _)).trans hR.large
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun k => mul_nonneg (a k).property.le (Nat.cast_nonneg _))
      (hr.mono fun _ hk => hk.small)
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ => abs_nonneg _) (hr.mono fun _ hk => hk.close)
  · filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop L, hr]
      with k hk hR p hp hp'
    exact hR.estimate p hp (hp'.trans (hk.trans (le_add_of_nonneg_right zero_le_one)))

theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (ha : Vanishing a)
    {P : ℕ → ℕ → ℕ+ → Prop} (hp : Compatible a P) :
    ∃ (R : ℕ → ℕ+) (C : ℝ), Schedule Δ B z a R C ∧
      ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ k in atTop, P (m k) k (R k) := by
  classical
  obtain ⟨C, hC, hc⟩ := rows hν hS h ht B ha
  let Q (j k : ℕ) (r : ℕ+) := Row Δ B z C j (a k) r ∧ P j k r
  have hu (j : ℕ) : ∀ᶠ k in atTop, ∃ r, Q j k r := by
    obtain ⟨t, h₁, h₂⟩ := ((hc j).and (hp j)).exists
    filter_upwards [h₁, h₂] with k hk hk' using ⟨width t (a k), hk, hk'⟩
  obtain ⟨m, hm, he⟩ := diagonal hu
  let R (k : ℕ) := Classical.epsilon (Q (m k) k)
  have hR : ∀ᶠ k in atTop, Q (m k) k (R k) :=
    he.mono fun _ hk => Classical.epsilon_spec hk
  exact ⟨R, C, schedule_of_rows hC hm (hR.mono fun _ hk => hk.1), m, hm,
    hR.mono fun _ hk => hk.2⟩

theorem exists_schedule (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (ha : Vanishing a) : ∃ R C, Schedule Δ B z a R C := by
  obtain ⟨R, C, hR, _⟩ := select hν hS h ht B ha
    (P := fun _ _ _ => True) (fun _ => .of_forall fun _ => .of_forall fun _ => trivial)
  exact ⟨R, C, hR⟩

end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
