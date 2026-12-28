module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Table

/-! Both components of each marked radial signal have the same
physical footprint as the original uncolored moving window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets)
open Response.Support (Inside patch signal_depends moving_depends)
open StatisticalMechanics.PhaseDiagram (rotateSpin)

variable {I : Type} {T : Grid.Table I} {m n : ℕ} {h : ℝ} {b : Spacing}

theorem color_agree {σ τ : SpinConfiguration 2} {s : Set Site}
    (he : ∀ i ∈ s, σ i = τ i) (d : Fin 2) :
    ∀ i ∈ s, color d σ i = color d τ i := by
  intro i hi
  exact congrArg (rotateSpin (N := 2)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap d 0))) (he i hi)

theorem inside_extend (ht : Inside T b h) (z : Spacing → Spacing)
    (hh : 0 < h) (hb : b.val ≤ h) (x : Fin m → Point 2) :
    Inside (extend T z b h x) b h := by
  constructor
  · rintro (i|i) d
    · exact ht.signal i d
    exact fun _ _ he => congrArg (h ^ 4 * ·)
      (signal_depends z (x i) hh hb (color_agree he d))
  rintro (i|i) a d
  · exact ht.velocity i a d
  exact fun _ _ he => congrArg (h ^ 4 * ·)
    (moving_depends z (x i) hh hb a (color_agree he d))

theorem inside {N : Nets} {q : Bool} (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (hn : 0 < n) (hh : 0 < h) (hℓ : N.length q = n * h)
    (w : Nets.Sample) (Q : ℝ) (x : Fin m → Point 2) :
    Inside (table N q w W ν z n h Q x) (mesh n) h := by
  refine inside_extend (Response.Support.ordinary ν W hn hh hℓ w Q) z hh ?_ x
  have hm := N.length_four q
  rw [Response.mesh_val hn, inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hn)]
  linarith only [hm, hℓ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
