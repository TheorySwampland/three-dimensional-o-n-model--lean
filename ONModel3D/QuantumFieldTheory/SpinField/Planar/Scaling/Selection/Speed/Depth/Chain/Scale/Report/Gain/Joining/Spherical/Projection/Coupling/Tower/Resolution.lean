module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Grid

/-! A terminal period power fixes the entire sequence of meshes.
The stopped sequence ends at an actual refinement of the same terminal mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Tower

open Filter Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Registration
open Atlas (Resolution)
open Critical (Spacing)

variable {κ : Type} {F : Frame κ} {M : Model F} {K : ℝ} {β k m n : ℕ}

theorem terminal (M : Model F) (hβ : F.period = β) (k : ℕ) :
    ∀ᶠ l : ℕ in atTop, Patch.Mesh M (F.period^k) (β^l) ∧ M.radius ≤ ((β^l:ℕ):ℝ) := by
  filter_upwards [Footprint.mesh M hβ k] with l hl
  have hp : 0 < ((β^l:ℕ):ℝ) := Nat.cast_pos.mpr hl.pos
  refine ⟨hl,?_⟩
  have hr := hl.radius
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul] at hr
  exact hr

namespace Measurement

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {s : Spacing} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}
    {a : Resolution} (w : Measurement X sp M K s t v m a.b)
    (hN : Patch.Mesh M K a.N)

include w hN

theorem scale (i : ℕ) : Patch.Mesh M K (a.width i) :=
  Footprint.refine_mesh w.configured.geometry hN w.steps w.positive i

theorem full_mesh (n : ℕ) {c : ℝ} (hc : c ≤ 4) :
    Patch.Mesh M K ((Projection.Tower.Path.full a n hc).n (Fin.last n)) :=
  w.scale hN (n-n)

theorem first_mesh (n : ℕ) {c τ : ℝ} (hc : c ≤ 4) (ht : τ ≤ Real.log 2) :
    Patch.Mesh M K ((Projection.Tower.Path.first a n hc ht).n
      (Fin.last (Reference.Intermediate.stop a.k n))) :=
  w.scale hN (n-Reference.Intermediate.stop a.k n)

end Measurement

end Coupling.Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
