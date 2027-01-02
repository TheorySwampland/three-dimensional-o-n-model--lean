module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Reflection

/-! Keep both the quadratic norm and the smaller absolute first moment of the current product. Only its exterior pairings matter at the next step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Letter.Packet.Field.Annulus (Local Prediction within band)
open Recovery.Strong.Magnetic (info_mono)
open scoped RealInnerProductSpace

variable {P : FieldLaw 2} {r R : Spacing} {X Y U V Z F : Φ → ℝ}
    {a b η T : ℝ} {j : ℕ}
variable {M : ℝ} {a : Strip T}

def Witness (P : FieldLaw 2) (r : Spacing) (X : Φ → ℝ) (M η : ℝ) :=
  ∃ U, Proxy P r X U ∧ lpNorm U 2 P.toMeasure ≤ M ∧
    (∫ ω, |U ω| ∂P.toMeasure) ≤ M * Real.sqrt η


theorem Strip.inside (a : Strip T) (hj : j < a.count) : Local (a.radius j) (a.test j) := by
  refine ⟨(a.annular j hj).mono (info_mono Set.inter_subset_left) le_rfl,1,fun ω => ?_⟩
  rw [abs_of_nonneg (a.range j hj ω).1]
  exact (a.range j hj ω).2

theorem Witness.initial (he : Rare P a η) :
    Witness P (a.radius 0) (history a.test 0) 1 η := by
  let r := a.radius 0
  let F := a.test 0
  have hf : Local r F := a.inside a.positive
  have hu := a.range 0 a.positive
  have h₁ : Local r 1 := ⟨measurable_const,1,fun _ => by simp⟩
  have h₂ := insert_norm (P := P) h₁ hf hu
  have h₃ := insert_mean h₁ hf hu (he 0 a.positive)
  have h₄ : lpNorm (1 : Φ → ℝ) 2 P.toMeasure = 1 := by simp
  rw [one_mul,h₄] at h₂ h₃
  rw [history_zero]
  exact ⟨F,⟨hf,hf,fun _ _ _ => rfl⟩,h₂,h₃⟩

theorem Witness.reflect (h : Witness P r X M η) {θ : Φ → Φ} (hm : Mirror P r θ) :
    (∫ ω, X ω * X (θ ω) ∂P.toMeasure) ≤ M^2 := by
  obtain ⟨U,hu,hn,_⟩ := h
  exact (hu.reflected hm).trans (pow_le_pow_left₀ lpNorm_nonneg hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
