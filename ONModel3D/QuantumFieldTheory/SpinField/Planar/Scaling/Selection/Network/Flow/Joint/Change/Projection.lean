module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Display

/-! The sampled change of coordinates is the projection of the
short-period column, measured at the long-period outer words.
Every outer word retains its own real coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Critical
open Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Mobius.Table (Outside)
open Slot (Room Placement table)
open Chart (analytic_comp)
open Letter.Period Letter.Period.Magnetic.Germ
open scoped Classical Matrix

variable {ι κ τ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ] [Fintype σ]
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem project_left (P : (κ → ℝ) →L[ℝ] σ → ℝ)
    {A : (ι → ℝ) → (τ → ℝ) →L[ℝ] κ → ℝ} (ha : AnalyticAt ℝ A 0) :
    array Z M (fun z => P.comp (A z)) = realArray Z M P * array Z M A := by
  ext i j
  have hx : AnalyticAt ℝ (fun z => A z (Pi.single j 1)) 0 :=
    analytic_apply ha analyticAt_const
  exact congrFun (real_apply Z M P hx) i

variable {Q : FieldLaw 2} {Δ a b q : ℝ}
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    [FiniteDimensional ℝ (low Q Δ 44)] {r : ℕ}
    {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {y : OrthonormalBasis τ ℝ (sector s.system s.orthogonal 44)}
    {z : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label a b →₀ ℝ} {d d' : κ → Outside →₀ ℝ}
    {F H : Frame κ} {N N' : Tuning κ} {u : Wide}
    (A : Result s e y z c d F N) (B : Result s e y z c d' H N')
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)

local notation "S" => (Invariant.spread s e y)
local notation "P" => (Invariant.fold s e y)

def measuredColumn (H : Frame κ) (x : (ι → ℝ) → Table.Map F.Tone) :
    Matrix κ (Fin r) (Separated.Quotient Z M) :=
  Matrix.of fun i j => ∑ k, H.ends.left i k • sample Z M (fun t =>
    Mark.observe h (table A) x (H.topWord k Frame.unit.2) t
      (localColumn A.solution h p S (x t) (Pi.single j 1)))

set_option maxHeartbeats 800000 in
theorem projection {x : (ι → ℝ) → Space F H} (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = base F H (table A) (table B) u.val) :
    array Z M (transition A B h p ∘ x) =
      realArray Z M B.data.project * (realArray Z M P * measuredColumn Z M A h p H (left ∘ x)) := by
  have hl := (left.analyticAt _).comp hx
  have h₀ : (left ∘ x) 0 = F.slice (table A) u.width := by
    rw [Function.comp_apply,hx₀,base,left_pair]
    rfl
  have hc := (localColumn_analytic h p S A.data).comp_of_eq hl h₀
  have he := analytic_comp ((exterior_analytic H h (table A) _).comp hl) hc
  have hm := project_left Z M B.data.project
    (analytic_comp (analyticAt_const (v := P)) he)
  refine hm.trans (congrArg (_ * ·) ((project_left Z M P he).trans (congrArg (_ * ·) ?_)))
  ext i j
  let f (k : Fin H.ends.count) (t : ι → ℝ) :=
    Mark.observe h (table A) (left ∘ x) (H.topWord k Frame.unit.2) t
      (localColumn A.solution h p S ((left ∘ x) t) (Pi.single j 1))
  have hf (k : Fin H.ends.count) : AnalyticAt ℝ (f k) 0 :=
    analytic_apply ((Slot.pairing_analytic h.fit.one h.upper u (H.topWord k Frame.unit.2)
      (table A) _).comp hl) (analytic_apply hc analyticAt_const)
  rw [array_read]
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,exterior_apply]
  refine (sample_sum Z M (g := fun k t => f k t * H.ends.left i k)
    (fun k => (hf k).mul analyticAt_const)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sample_mul Z M (hf k) analyticAt_const,sample_const,mul_smul_comm]
  exact congrArg (H.ends.left i k • ·) (mul_one (sample Z M (f k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
