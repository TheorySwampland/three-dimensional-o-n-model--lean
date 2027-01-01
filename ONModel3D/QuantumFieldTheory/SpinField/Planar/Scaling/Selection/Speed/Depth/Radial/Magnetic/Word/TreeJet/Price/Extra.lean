module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Reserve

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Setting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select the calibrated tree price after fixing the unit and before spreading the available budget across a tuning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label averaged)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Radial.Magnetic.Word
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))


variable {s e u} {hν : IsFreeBoundaryState betaChi ν}


def Layout.jetBook (l : Layout hν S p s e u) (τ : Spacing) : Flow.Mark.Book κ :=
  ⟨l.R.val/32,l.R.val/16,by linarith only [l.small],Δ,τ,
    averaged s.system s.orthogonal e l.c,averaged s.system s.orthogonal e l.d⟩

def Layout.TreePrice (l : Layout hν S p s e u) (D : ℝ) :=
  ∃ a : Arm.Rate, a.r = Flow.markPrice ((3^l.a:ℕ):ℝ) ∧
    a.C*(a.T+a.T) ≤ l.first.frame.cost ∧
    Nonempty (TreeJet.Setting ν (l.jetBook l.first.frame.ends.unit) D l.M l.C
      (((3^l.a:ℕ):ℝ)^(-(3+6*l.δ))) a)

theorem Layout.treejet (l : Layout hν S p s e u) {D : ℝ} (hD : 1 ≤ D) :
    l.Allows (fun a => a.TreePrice D) := by
  let B : ℝ := ((3^l.a:ℕ):ℝ)
  have hb : 1 < B := by
    unfold B
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (3:ℕ)) l.depth.ne'
  have hp := one_pos.trans hb
  have hq : B^(-(3+6*l.δ)) < Flow.markPrice B :=
    (Real.rpow_lt_rpow_of_exponent_lt hb (by linarith only [l.positive.1] :
      -(3+6*l.δ) < -(3+4*l.δ))).trans_le l.wall.price
  have hs : Flow.markPrice B ≤ 1 := by
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (inv_nonneg.mpr hp.le)
      (inv_le_one_of_one_le₀ hb.le))).trans (Real.exp_le_one_iff.mpr (by norm_num))
  refine .of_forall fun k => ?_
  let τ : Spacing := ⟨(B^k)⁻¹,inv_pos.mpr (pow_pos hp _)⟩
  obtain ⟨a,ha,⟨ht⟩⟩ := TreeJet.setting hν (l.jetBook τ) (A₀ := l.M) hD l.cost
    (Real.rpow_pos_of_pos hp _) hq hs
  filter_upwards [eventually_ge_atTop (a.C*(a.T+a.T))] with T hT f hf he _
  have hu : f.frame.ends.unit = τ := Subtype.ext hf
  refine ⟨a,ha,hT.trans_eq he.symm,?_⟩
  change Nonempty (TreeJet.Setting ν (l.jetBook f.frame.ends.unit) D l.M l.C
    (B^(-(3+6*l.δ))) a)
  rw [hu]
  exact ⟨ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
