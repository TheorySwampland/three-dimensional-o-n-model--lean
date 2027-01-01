module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Recover

/-! For the stationary output only the whole score product is needed. Its second moment carries one geometric factor, independent of the error in the predicted value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel

open Finset Filter
open scoped Topology

variable {A : Type}

structure Priced (T : Panel A) (u : T.Test → ℝ) (z : ℝ) (J : ℕ) (B K c E : ℝ) : Prop where
  whole : (∑ o ∈ T.atoms, u (T.joint o) * (∏ i ∈ T.legs, T.score u o i)^2) ≤
    ((2*B)^T.legs.card * E)^2
  total : |T.total u - z| ≤ (2*B*(1+K))^T.legs.card * Real.exp (-c*J)

theorem Priced.limit {T : Panel A} {u : T.Test → ℝ} {z : ℕ → ℝ} {x : ℝ}
    {j : ℕ} {B K c E : ℝ} (hz : Tendsto z atTop (𝓝 x))
    (h : ∀ᶠ n in atTop, T.Positive u ∧ T.Priced u (z n) j B K c E) :
    T.Positive u ∧ T.Priced u x j B K c E := by
  obtain ⟨n,hp,hr⟩ := h.exists
  exact ⟨hp,hr.whole,le_of_tendsto ((tendsto_const_nhds.sub hz).abs)
    (h.mono fun _ hi => hi.2.total)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel
end
