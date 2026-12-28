module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Band

/-! The first centered magnetic band consists of genuine energy
eigenvectors. It suffices that the one-step heat preserves spin
invariance and fixes the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Selection.Threshold Mirror
open scoped InnerProductSpace

variable {P : Fiber} {Ω x : P.E} {d : ℝ}

theorem lower_cut (P : Fiber) (d : ℝ) :
    ∃ a < d, ∀ b < d, level P.heat b ≤ band P.heat a := by
  let A := {b | b ∈ levels P d ∧ b < d}
  have hf : A.Finite := (finite P d).subset fun _ hb => hb.1
  by_cases hh : A.Nonempty
  · obtain ⟨a,ha⟩ := hf.isCompact.exists_isGreatest hh
    refine ⟨a,ha.1.2,fun b hb => ?_⟩
    by_cases he : level P.heat b = ⊥
    · rw [he]
      exact bot_le
    exact level_le_band (ha.2 ⟨⟨hb.le,he⟩,hb⟩)
  refine ⟨d-1,by linarith,fun b hb => ?_⟩
  by_cases he : level P.heat b = ⊥
  · rw [he]
    exact bot_le
  exact (hh ⟨b,⟨hb.le,he⟩,hb⟩).elim

theorem remainder (hx : x ∈ band P.heat d) :
    ∃ a < d, P.heat x - Real.exp (-d) • x ∈ band P.heat a := by
  obtain ⟨a,ha,hb⟩ := lower_cut P d
  let L := P.heat.toLinearMap - Real.exp (-d) • LinearMap.id
  have hh : band P.heat d ≤ (band P.heat a).comap L := by
    refine iSup_le fun b y hy => ?_
    change P.heat y - Real.exp (-d) • y ∈ band P.heat a
    change y ∈ level P.heat b.val at hy
    rw [show P.heat y = Real.exp (-b.val) • y from Module.End.mem_eigenspace_iff.mp hy]
    rcases b.property.eq_or_lt with he|hl
    · rw [he,sub_self]
      exact Submodule.zero_mem _
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hb _ hl hy))
      (Submodule.smul_mem _ _ (hb _ hl hy))
  exact ⟨a,ha,hh hx⟩

theorem magnetic_heat (hx : x ∈ P.magnetic) : P.heat x ∈ P.magnetic := by
  refine P.mem_magnetic.mpr fun χ => ?_
  rw [← P.commute,P.mem_magnetic.mp hx,map_zero]

theorem First.level (hf : First P Ω d) (hv : P.heat Ω = Ω)
    (hi : ∀ y ∈ P.invariant, P.heat y ∈ P.invariant) (hx : x ∈ singlet P Ω d) :
    P.heat x = Real.exp (-d) • x := by
  obtain ⟨a,ha,hm⟩ := remainder hx.2
  have hz : P.heat x ∈ (ℝ ∙ Ω)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have he : ⟪Ω,P.heat x⟫_ℝ = ⟪P.heat Ω,x⟫_ℝ := (P.symmetric Ω x).symm
    rw [he,hv]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx.1.2
  have hh : P.heat x - Real.exp (-d) • x ∈ singlet P Ω a :=
    ⟨Submodule.sub_mem _ ⟨⟨magnetic_heat hx.1.1.1,hi x hx.1.1.2⟩,hz⟩
      (Submodule.smul_mem _ _ hx.1),hm⟩
  rw [hf.2 _ ha,Submodule.mem_bot] at hh
  exact sub_eq_zero.mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
