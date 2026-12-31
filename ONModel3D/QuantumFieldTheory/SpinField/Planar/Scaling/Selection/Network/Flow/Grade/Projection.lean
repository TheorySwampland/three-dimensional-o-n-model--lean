module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Projection

/-! Rows of the transition matrix are obtained from the long exterior tests, with no identification between the two alphabets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Joint Joint.Change
open Eliminate (low Label realize)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed fixedEigen mem_eigen)
open Mobius.Table (Outside)
open Slot (Room Placement table)
open ContinuousLinearMap (adjoint)
open Chart (analytic_comp)

variable {Q : FieldLaw 2} {Δ a b q P : ℝ} {κ τ ι σ : Type} [Fintype κ] [Fintype ι]
    [Fintype τ] [Fintype σ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] [FiniteDimensional ℝ (low Q Δ P)] {r : ℕ}
    {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {y : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {f : OrthonormalBasis τ ℝ (low Q Δ P)}
    {g : OrthonormalBasis σ ℝ (sector s.system s.orthogonal P)}
    {z : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label a b →₀ ℝ} {d : κ → Outside →₀ ℝ}
    {F : Frame κ} {N : Tuning κ} {u : Wide} {β j : ℕ} {A v l m : ℝ}
    {c₀ : τ → Label l m →₀ ℝ} {d₀ : τ → Outside →₀ ℝ}
    (L : Result s e y z c d F N) (B : Template s f g z l m A β j c₀ d₀ v)
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)

local notation "E" => (Fin r → ℝ)
local notation "S" => (Invariant.spread s e y)
local notation "H" => B.frame
local notation "U" => (Fixed.fold s f g)

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Classical Matrix

variable {α : Type} [Fintype α] [DecidableEq α] (Z : α → MvPowerSeries α ℝ) (M : ℕ)

def measured (x : (α → ℝ) → Table.Map F.Tone) :
    Matrix τ (Fin r) (Separated.Quotient Z M) :=
  Matrix.of fun i j => ∑ k, B.frame.ends.left i k • sample Z M (fun t =>
    Mark.observe h (table L) x (B.frame.topWord k Frame.unit.2) t
      (localColumn L.solution h p S (x t) (Pi.single j 1)))

set_option maxHeartbeats 1000000 in
theorem projection {x : (α → ℝ) → Space F H} (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = base F H (table L) B.result.table u.val) :
    array Z M (transition L B h p ∘ x) =
      realArray Z M B.result.data.project * (realArray Z M U * measured L B h p Z M (left ∘ x)) := by
  have hl := (left.analyticAt _).comp hx
  have h₀ : (left ∘ x) 0 = F.slice (table L) u.width := by
    rw [Function.comp_apply,hx₀,base,left_pair]
    rfl
  have hc := (localColumn_analytic h p S L.data).comp_of_eq hl h₀
  have he := analytic_comp ((exterior_analytic H h (table L) _).comp hl) hc
  have hm := project_left Z M B.result.data.project
    (analytic_comp (analyticAt_const (v := U)) he)
  refine hm.trans (congrArg (_ * ·) ((project_left Z M U he).trans (congrArg (_ * ·) ?_)))
  ext i j
  let readAt (k : Fin B.frame.ends.count) (t : α → ℝ) :=
    Mark.observe h (table L) (left ∘ x) (B.frame.topWord k Frame.unit.2) t
      (localColumn L.solution h p S ((left ∘ x) t) (Pi.single j 1))
  have hf (k : Fin B.frame.ends.count) : AnalyticAt ℝ (readAt k) 0 :=
    analytic_apply ((Slot.pairing_analytic h.fit.one h.upper u (B.frame.topWord k Frame.unit.2)
      (table L) _).comp hl) (analytic_apply hc analyticAt_const)
  rw [array_read]
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,exterior_apply]
  refine (sample_sum Z M (g := fun k t => readAt k t * B.frame.ends.left i k)
    (fun k => (hf k).mul analyticAt_const)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sample_mul Z M (hf k) analyticAt_const,sample_const,mul_smul_comm]
  exact congrArg (B.frame.ends.left i k • ·) (mul_one (sample Z M (readAt k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
