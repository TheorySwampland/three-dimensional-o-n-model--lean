module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Loop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Edge

/-! From measured force and work bounds to the tested pressure loop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {X : Type*} [TopologicalSpace X] {K : Set X} {P : X}
  {E : Experiment K} {T : ℝ} {n : ℕ} {b : ℕ → ℝ}
  {V W : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ} {A : Shoulder} {g : ℝ → ℝ → ℝ}
  {H : Pressure E P T n} {B : ℝ} {f : ℝ → ℝ}

/-- The truncated two-contact identity with its error bounded at the
actual mesh and angles. Both residual forces are measured there.
The ratio-dependent coefficient need not be bounded near zero. -/
structure Join (H : Pressure E P T n) (A : Shoulder) (V W : ℕ → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (b t : ℕ → ℝ) where
  force : Force A g b t T n
  near : ℕ → ℝ
  opposite : ℕ × ℕ → ℝ
  angular : ∀ᶠ z in angles, IntervalIntegrable (Pressure.front A V t z) volume 0 T ∧
    tested (Pressure.front A V t z) T n = (force.base z.2 + near z.2) / 2 + opposite z
  residual : ∃ (a : ℕ) (C : ℝ) (K : ℝ → ℝ), ∀ᶠ z in contacts,
    |H.read b z - ((near z.2.2 + force.far z.2.2) / 2 +
      opposite z.2 - force.same z.2 + force.single z)| ≤
      C * z.1 + K z.1 * (|force.work z.2| + mass a (Work.edge W a (t z.2.2) z.2.1))

/-- First pass to the mesh and aperture limits at a fixed angle ratio.
Only the residual term linear in that ratio survives. -/
def Join.loop (J : Join H A V W g b t)
    (h : Profile g t f B) (hb : Tendsto b atTop (𝓝[>] 0))
    (hT : 0 < T)
    (hw : ∀ a, Tendsto (fun z : ℕ × ℕ => mass a (Work.edge W a (t z.2) z.1))
      angles (𝓝 0)) :
    Pressure.Loop H A V b t (velocity f) where
  base := J.force.base
  near := J.near
  far := J.force.far
  same := J.force.same
  opposite := J.opposite
  single := J.force.single
  angular := J.angular
  force := J.force.same_limit h hb hT
  isolated := J.force.isolated_limit h hb
  join := by
    obtain ⟨a, C, K, hK⟩ := J.residual
    refine ⟨C, fun z => K z.1 * (|J.force.work z.2| + mass a (Work.edge W a (t z.2.2) z.2.1)),
      .of_forall fun r => ?_, hK⟩
    simpa only [abs_zero, zero_add, mul_zero] using
      (((J.force.work_limit h hb).abs.add (hw a)).const_mul (K r))

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
