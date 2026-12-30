module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Solution
import Mathlib.Tactic.Linarith

/-! The reference response with identified physical columns and symmetry maps. Only the two normalizing rows of the tuning are chosen here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (fixed fixed_closed fixedEigen sector)
open Mobius.Table (Kit diagram)
open Diagram (Graph)

variable {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ}

/-- The magnetic table at the reference law, with its two marked ends and
the measured period column. The geometric parameters of the tuning remain
unchanged. -/
structure Calibration (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (b : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (F : Frame κ) (N : Tuning κ) (k : Kit κ)
    (f : (κ → ℝ) →L[ℝ] space Q Δ) (g : space Q Δ →L[ℝ] κ → ℝ) (D : (κ → ℝ) →L[ℝ] κ → ℝ) where
  normal : Fin 2 → κ → ℝ
  vacuum : κ → ℝ
  valid : Realization F {N with normal, vacuum} (normalizedKernel Q) Δ k f g D
  control : Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3)
  bound : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
    diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)
  solution : F.Solvable ι {N with normal, vacuum} r (baseline F.period valid.sound F.cost_pos bound)
    (reference (normalizedKernel Q) Δ k F.protect F.ratio.val)
  data : solution.PeriodData
  fold : solution.fold = Frame.array (Invariant.fold s e u)
  spread : solution.spread = Frame.array (Invariant.spread s e u)
  column : data.column = (Invariant.fold s e u).comp
    (g.comp ((fixed s.system s.orthogonal).subtypeL.comp (Invariant.energy s b)))

namespace Spectrum

variable (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (b : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
local notation "K" => normalizedKernel Q

include s in
theorem value_one : Mobius.Table.value K 1 = 1 := by
  have h := Mobius.Table.inner_state s.system.geometry.conformal
    Mobius.Table.clean_one Mobius.Table.clean_one
  rw [map_one (Mobius.Table.act Δ (Mobius.sphere 0 1 one_pos)),one_mul,← vacuum_state] at h
  exact h.symm.trans (Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum.norm_one s.system)

theorem calibrate (h : Realization F N K Δ k f g D)
    (hu : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram K Δ k F.ratio.val ω.2.val)) (hn : N.finer ≠ 0)
    (c : Control (radial K Δ F.ratio.val) f g D (F.ratio.val^3))
    (a : Slice (fixed s.system s.orthogonal) (radial K Δ F.ratio.val) f g
      (Invariant.fold s e u) (Invariant.spread s e u)) :
    Nonempty (Calibration s e u b F N k f g D) := by
  have hB : 1 < F.ratio.val := by linarith only [h.fit.protect,h.fit.ratio_ge]
  obtain ⟨p,n,hp,hep,hip⟩ := s.point_channel hB c (F.pointFactor_pos N Δ)
  obtain ⟨v,w,hv,hev,hiv⟩ := s.vacuum_channel hB c
  let M := {N with normal := n, vacuum := w}
  have hM : Realization F M K Δ k f g D :=
    ⟨h.geometry,h.linear,h.small,h.fit,h.soft,
      ⟨h.paid.bridge,h.paid.vacuum,h.paid.point,h.paid.probe,h.paid.outer,h.paid.long,
        h.paid.fine,h.paid.apart,h.paid.soft⟩,h.prints⟩
  let _ : CompleteSpace (fixed s.system s.orthogonal) :=
    (fixed_closed s.system s.orthogonal).completeSpace_coe
  have hc := Invariant.channel s e u b hB a c
  obtain ⟨J,hJ⟩ := hc.detector
  have ho := baseline_steady F.period_gt hM.sound F.cost_pos hu s.value_one
  obtain ⟨z,d,hf,hs,hc',_⟩ := hM.solvable c.inverse c.unit ho s.small hn
    hp hep hip hv hev hiv (a.coefficient c) hc hJ
  exact ⟨n,w,hM,c,hu,z,d,hf,hs,hc'⟩

end Spectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
