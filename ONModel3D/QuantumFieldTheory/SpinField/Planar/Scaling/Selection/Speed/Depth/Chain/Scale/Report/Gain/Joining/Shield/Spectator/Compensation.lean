module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Budget
import Mathlib.Tactic.Linarith

/-! Keep part of the strict cubic reserve when the marked grading changes. A smaller intermediate width gives the same original placement at both prescribed widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network Filter NonGaussian
open Eliminate (low Label averaged)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Equator.Rigid (normalizedKernel normalizedLaw Measured axialUnit Growth)
open Report.Gain.Joining.Calibration
open Report.Gain.Joining.Shield.Spectator
open Radial.Magnetic.Word
open High.Reprice (Transport)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {hν : IsFreeBoundaryState betaChi ν} (l : Layout hν S p s e u)
    {μ θ η : Flow.Wide} {a : ℝ} {r : ℕ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}

set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

local notation "ratio₀" => (((3 ^ l.a : ℕ) : ℝ))
local notation "unit₀" => l.first.frame.ends.unit
local notation "b₀" => l.jetBook unit₀
local notation "q₀" => (ratio₀ ^ (-(3 + 6 * l.δ)))

variable {l}

theorem Layout.Projected.coat_small (hl : l.Projected)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hw : μ.val < θ.val) :
    ∃ z : Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ,
      z.gain.a * q₀ ≤ Flow.markPrice ratio₀ := by
  have hb : 1 < ratio₀ := by
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (3:ℕ)) l.depth.ne'
  have hb' := zero_lt_one.trans hb
  let c := 2*l.δ
  have hc : 0 < c := mul_pos two_pos l.positive.1
  let v := min θ.val (μ.val + c * Real.log ratio₀)
  have hv : μ.val < v := lt_min hw (lt_add_of_pos_right _ (mul_pos hc (Real.log_pos hb)))
  have hv' : v ≤ θ.val := min_le_left _ _
  let θ' : Flow.Wide := ⟨v,μ.nonneg.trans hv.le,hv'.trans θ.le_one⟩
  obtain ⟨z⟩ := hl.coating y (μ := μ) (θ := θ') hv
  have hz : Real.log z.gain.a ≤ θ.val - μ.val :=
    z.wide.trans (sub_le_sub_right hv' _)
  let a : Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ :=
    ⟨z.exponent,z.price,z.inner,z.outer,z.paid,z.gain,z.eq,hz,z.exponent_eq,z.budget,z.range⟩
  have he : z.gain.a ≤ ratio₀^c := by
    apply (Real.log_le_log_iff (one_pos.trans_le z.gain.one)
      (Real.rpow_pos_of_pos hb' c)).mp
    rw [Real.log_rpow hb']
    have hv'' : θ'.val ≤ μ.val + c * Real.log ratio₀ := min_le_right _ _
    exact z.wide.trans (by linarith only [hv''])
  refine ⟨a,(mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hb'.le _)).trans ?_⟩
  rw [← Real.rpow_add hb',show c + -(3+6*l.δ) = -(3+4*l.δ) by unfold c; ring]
  exact l.wall.price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
