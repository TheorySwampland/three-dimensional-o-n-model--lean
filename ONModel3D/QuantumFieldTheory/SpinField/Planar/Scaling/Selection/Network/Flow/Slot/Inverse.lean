module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Denominator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Calibration

/-! The denominator of the local reading has an analytic inverse at each admissible reference table. Its inverse acts on both positive and negative Laurent indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Critical
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} (o : F.Tables) (u : Wide)

def ladders (x : Table.Map F.Tone) : ListTable κ :=
  (F.ladders o).sampled u (F.put o u.width x)

theorem ladders_analytic : AnalyticAt ℝ (ladders o u) (F.slice o u.width) := by
  exact ((F.ladders o).analytic_sampled u).comp_of_eq (put_analytic o u _)
    (F.put_slice o u.width)

def inverse (γ : ℝ) (x : Table.Map F.Tone) : Transfer κ :=
  (denominator F γ (ladders o u x))⁻¹ʳ

variable {o} {Q : FieldLaw 2} {Δ γ : ℝ} {k : Kit κ} {N : Tuning κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ} {D : Block κ}
    (h : Realization F N (normalizedKernel Q) Δ k f g D)
    (hv : Steady F.cost F.period_pos o (reference (normalizedKernel Q) Δ k F.protect F.ratio.val))
    (hc : Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3))
    (hγ : 0 ≤ γ) (hL : γ ≤ F.ratio.val^3)
    (ht : IsUnit (1 - Line.move 1 (γ • radial (normalizedKernel Q) Δ F.ratio.val)))

theorem inverse_at (hu : IsUnit (denominator F γ (ladders o u (F.slice o u.width)))) :
    AnalyticAt ℝ (inverse o u γ) (F.slice o u.width) := by
  obtain ⟨v,he⟩ := hu
  have hi : AnalyticAt ℝ Ring.inverse (denominator F γ (ladders o u (F.slice o u.width))) :=
    he ▸ analyticAt_inverse v
  have hd := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ListTable κ) (F := Transfer κ)
    (denominator F γ) (ladders o u (F.slice o u.width))
  exact (hi.comp hd).comp (ladders_analytic o u)

include h hv hc hγ hL ht

theorem denominator_unit :
    IsUnit (denominator F γ (ladders o u (F.slice o u.width))) := by
  let v := reference (normalizedKernel Q) Δ k F.protect F.ratio.val
  let t := radial (normalizedKernel Q) Δ F.ratio.val
  rw [ladders,F.put_slice,Symbol.sampled_base _ rfl hv]
  refine (denominator_eq F hγ hL (bounded ((F.ladders o).form v)) (C := g.comp f)
    (A := marked t f g D) ?_ ?_).symm ▸ core_unit hc hγ hL ht
  · apply matrix_ext
    intro i j
    rw [atLevel_entry,Symbol.bounded_form _ rfl hv,← h.pairing o,entry_matrix,bounded_finite]
    rfl
  · intro n
    apply matrix_ext
    intro i j
    rw [atLevel_entry,Symbol.bounded_form _ rfl hv,map_smul,h.ladders o]
    rfl

theorem inverse_analytic : AnalyticAt ℝ (inverse o u γ) (F.slice o u.width) :=
  inverse_at u (denominator_unit u h hv hc hγ hL ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
