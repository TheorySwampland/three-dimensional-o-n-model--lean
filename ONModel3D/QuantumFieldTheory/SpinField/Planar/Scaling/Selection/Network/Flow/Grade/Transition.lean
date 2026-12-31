module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Matrix
import Mathlib.Tactic.NormNum

/-! Read the original invariant column on the exterior words of the high template. The two spectral bands and their finite dimensions need not coincide. -/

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

def transition (x : Space F H) : E →L[ℝ] E :=
  B.result.data.project.comp ((U).comp ((exterior H h (table L) (left x)).comp
    (localColumn L.solution h p S (left x))))

set_option maxHeartbeats 800000 in
theorem transition_analytic :
    AnalyticAt ℝ (transition L B h p) (base F H (table L) B.result.table u.val) := by
  have he := analytic_comp (exterior_analytic H h (table L) _)
    (localColumn_analytic h p S L.data)
  have hf := analytic_comp (analyticAt_const (v := B.result.data.project))
    (analytic_comp (analyticAt_const (v := U)) he)
  exact hf.comp_of_eq (left.analyticAt _) (left_pair _)

set_option maxHeartbeats 800000 in
theorem transition_base (hA : F.protect = B.frame.protect)
    (hd : Invariant.Intertwines s (realize e d Q Δ)) :
    transition L B h p (base F H (table L) B.result.table u.val) = 1 := by
  let I := (fixed s.system s.orthogonal).subtypeL.comp (Invariant.energy s z)
  have hB : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have he (w : E) :
      F.ratio.val^3 • radial (normalizedKernel Q) Δ F.ratio.val ((I) w) = (I) w := by
    have hh := radial_fixed_iff (x := (I) w) s.system hB (show (3:ℝ) < 44 by norm_num)
    rw [Real.rpow_ofNat] at hh
    exact hh.mpr (mem_eigen.mp ((Coordinate.chart z).symm w).property.1)
  have hl : (S).comp L.data.column = (Coordinate.read e (adjoint (realize e d Q Δ))).comp (I) := by
    rw [L.column]
    exact ContinuousLinearMap.ext fun w =>
      Invariant.expand s e y (Invariant.reads s hd (Invariant.energy s z w))
  have hm := read_base L.valid B.result.valid hA L.control L.data h p S (I) he hl
  have h₀ : left (base F H (table L) B.result.table u.val) = F.slice (table L) u.width :=
    left_pair _
  rw [transition,h₀,hm,← B.result.column,B.result.data.normalized]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
