module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Extra
import Mathlib.Tactic.Linarith

/-! Reserve a single endpoint allowance on the actual short clock, after fixing the unit and before selecting the price or the alphabet. -/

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

theorem Layout.short_band (τ : Spacing) : FiniteDimensional ℝ (low Q (l.jetBook τ).base 44) :=
  inferInstanceAs (FiniteDimensional ℝ (low Q Δ 44))

attribute [local instance] Layout.short_band

def Layout.Spectators (l : Layout hν S p s e u) : Prop :=
  ∃ t : ℕ → ℝ, Clock ν S p Q t ∧
    ∃ a : Schedule hν (l.jetBook l.first.frame.ends.unit) e l.R l.A (3^l.a)
      l.M l.C (3+6*l.δ) t, a.D ≤ l.first.frame.cost

theorem Layout.reserve_spectators (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    l.Allows Layout.Spectators := by
  obtain ⟨t,ht⟩ := clock_of_cluster hQ
  have hb : 1 < ratio₀ := by
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (3:ℕ)) l.depth.ne'
  refine .of_forall fun k => ?_
  let τ : Spacing := ⟨(ratio₀^k)⁻¹,inv_pos.mpr (pow_pos (zero_lt_one.trans hb) _)⟩
  have hu : τ.val ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)
  obtain ⟨U,hU,hE⟩ := l.wall.effective τ
  have hr : l.R.val < 1/2 := by linarith only [l.small]
  have hh : (l.jetBook τ).hi < l.R.val := by
    change l.R.val/16 < l.R.val
    have hp' : 0 < l.R.val := l.R.property
    linarith only [hp']
  obtain ⟨a⟩ := ht.schedule (b := l.jetBook τ) (e := e) hS hp hw
    ((by norm_num : (32:ℝ) ≤ 4096).trans l.protect) l.wall.ready.ratio hr
    l.span hh hu l.mass l.cost hU hE
  filter_upwards [eventually_ge_atTop a.D] with T hT f hf he _
  have hu' : f.frame.ends.unit = τ := Subtype.ext hf
  refine ⟨t,ht,?_⟩
  change ∃ b : Schedule hν (l.jetBook f.frame.ends.unit) e l.R l.A (3^l.a)
    l.M l.C (3+6*l.δ) t, b.D ≤ f.frame.cost
  rw [hu']
  exact ⟨a,hT.trans_eq he.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
