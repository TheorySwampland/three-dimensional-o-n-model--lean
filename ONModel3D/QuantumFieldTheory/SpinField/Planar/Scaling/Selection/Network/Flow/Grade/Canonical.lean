module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain

/-! The expression formed with the physical inverse represents every weighted formal diagram on the same real domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter Mark
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Germ (formal formal_mul formal_sum)
open scoped Topology Ring Classical

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {F : Frame κ}

variable {L : Mark.Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] (MvPowerSeries ι ℝ)} {U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ}
variable {D : Module.End (MvPowerSeries ι ℝ) (κ → (MvPowerSeries ι ℝ))}

open Letter.Period.Magnetic.Print (canonical scaled)
open Speed.Depth.Radial.Magnetic.Word

variable (b : Book κ) (h : Physical Z L U) (hu : IsUnit (matrixAt F U 0))
    {a : ℝ} {η : Wide}

include h hu

theorem Physical.canonical (hd : ∀ y, gram F L (D y) = y) (w : Family) :
    Realizes Z (Print.canonical b F L D w)
      (fun z => Print.canonical b F (U z) (dualAt F U z) w) := by
  refine program _ (g := fun z => Cut.Free.slot (U z) (b.labels F.ratio (Tree.data w))
    (Book.key (s := form (kinds w)) (dualAt F U z))) ?_
  rintro (s|k)
  · simp only [Cut.Free.slot,← Source.list_word]
    exact h.realizes _
  exact h.real_dual hu hd _ _

theorem Physical.common :
    ∀ᶠ z in 𝓝 0, ∀ w, AnalyticAt ℝ
      (fun y => Print.canonical b F (U y) (dualAt F U y) w) z := by
  have ht := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((h.dual hu).2 i j).eventually_analyticAt
  filter_upwards [h.analytic,ht] with z hz hd w
  refine program_analytic _ (g := fun y => Cut.Free.slot (U y) (b.labels F.ratio (Tree.data w))
    (Book.key (s := form (kinds w)) (dualAt F U y))) ?_
  rintro (s|k)
  · simp only [Cut.Free.slot,← Source.list_word]
    exact hz _
  exact hd _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
