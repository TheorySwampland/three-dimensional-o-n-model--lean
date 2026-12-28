module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Ground

/-! The decomposition into orthogonal positive parts is automatic
in the physical cone. For simplicity it remains to test communication
of disjoint positive states under radial heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (Projection PositivePlane Order Irreducible SimpleBottom evolve)

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P (u : Filter ι)} {χ ψ : P.Charge} {x : P.E}
  (ha : PositivePlane A) (ho : Order P χ)

include ha ho

theorem separate (x : P.E) :
    ∃ y z, x = y-z ∧ y ∈ P.positive ∧ z ∈ P.positive ∧ ⟪z,y⟫_ℝ = 0 := by
  have hv : Tendsto (fun i => dist (A.lift i x) (A.lift i x)) (u : Filter ι) (𝓝 0) := by
    simp
  have hb := (A.norm x).eventually_le_const (lt_add_one _)
  obtain ⟨y,_,hp⟩ := Mixing.project A (V := fun i => Lp.posPart (A.lift i x))
    (by positivity : 0 ≤ ‖x‖+1) (hb.mono fun _ hi => (pos_bound _).trans hi)
  obtain ⟨hy,hz,he⟩ := pos_ortho ha ho hv hb hp
  exact ⟨y,y-x,(sub_sub_cancel ..).symm,hy,hz,(real_inner_comm ..).trans he⟩

theorem disjoint {y z : P.E} (hy : y ∈ P.positive) (hz : z ∈ P.positive)
    (he : ⟪z,y⟫_ℝ = 0) : ⟪P.project χ z,P.project χ y⟫_ℝ = 0 := by
  have hs := (ho.dual _).mp (ho.complement z hz) _ hy
  rw [inner_sub_left,he,zero_sub,neg_nonneg] at hs
  rw [← symmetric ho,Model.project ho]
  exact le_antisymm hs ((ho.dual _).mp (positive ha ho hz) _ hy)

theorem parts (hx : P.project χ x = x) :
    ∃ y z, x = y-z ∧ y ∈ P.positive ∧ z ∈ P.positive ∧
      P.project χ y = y ∧ P.project χ z = z ∧ ⟪z,y⟫_ℝ = 0 := by
  obtain ⟨y,z,he,hy,hz,hd⟩ := separate ha ho x
  exact ⟨P.project χ y,P.project χ z,by rw [← map_sub,← he,hx],
    positive ha ho hy,positive ha ho hz,Model.project ho _,Model.project ho _,
    disjoint ha ho hy hz hd⟩

theorem simple
    (hr : ∀ y z, y ∈ P.positive → z ∈ P.positive → P.project χ y = y → P.project χ z = z →
      y ≠ 0 → z ≠ 0 → ⟪z,y⟫_ℝ = 0 → ∃ n, 0 < ⟪evolve P n z,y⟫_ℝ) :
    SimpleBottom P χ := by
  refine Irreducible.simple ⟨fun _ => parts ha ho,?_⟩
  intro y z hy hz hy' hz' h₁ h₂
  rcases ((ho.dual _).mp hz _ hy).eq_or_lt with he | he
  · exact hr y z hy hz hy' hz' h₁ h₂ he.symm
  exact ⟨0,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
