module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading

/-! Read each marker in the normalized field. The orthogonal
projection lets the functional act on arbitrary square-integrable
readings and is the identity on the entire local magnetic space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Radial (System Ambient interior inward inward_norm)
open Selection.Letter.Packet.Field.Annulus (Local)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter
open UniqueCFT.Report (Law)

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {P V : Reader (A × Tag.Bits)}

def ball : Spacing := ⟨2,zero_lt_two⟩

local instance complete (Q : FieldLaw 2) : CompleteSpace (interior Q 0 ball) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def read (s : System Q Δ) : Ambient Q →L[ℝ] space Q Δ :=
  (inward s 0 ball).comp (interior Q 0 ball).orthogonalProjectionOnto

theorem read_local (s : System Q Δ) (x : interior Q 0 ball) :
    read s x.val = inward s 0 ball x := by
  rw [read,ContinuousLinearMap.comp_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem read_norm (s : System Q Δ) (x : Ambient Q) : ‖read s x‖ ≤ ‖x‖ :=
  (inward_norm s 0 ball _).trans ((interior Q 0 ball).norm_orthogonalProjectionOnto_apply_le x)

theorem marker_mem (Q : FieldLaw 2) (P : Reader (A × Tag.Bits)) (i : Fin 2) :
    MemLp (marker P i) 2 (normalizedLaw Q).toMeasure :=
  MemLp.of_bound (marker_measurable _ _).aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (marker_le P i ω))

def vector (Q : FieldLaw 2) (P : Reader (A × Tag.Bits)) (i : Fin 2) : Ambient Q :=
  (marker_mem Q P i).toLp _

theorem vector_ae (Q : FieldLaw 2) (P : Reader (A × Tag.Bits)) (i : Fin 2) :
    vector Q P i =ᵐ[(normalizedLaw Q).toMeasure] marker P i :=
  (marker_mem Q P i).coeFn_toLp

theorem local_read (s : System Q Δ) {i : Fin 2} (h : Local ball (marker P i)) :
    read s (vector Q P i) = h.read s :=
  read_local s (h.vector s)

theorem marker_difference (P V : Reader (A × Tag.Bits)) (i : Fin 2) (ω : Field 2) :
    |marker P i ω - marker V i ω| ≤ Variation (signed P V) ω := by
  simp only [marker,Law.mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [← sub_mul,abs_mul,Tag.abs_mark,mul_one]
  rfl

theorem vector_difference (Q : FieldLaw 2) (P V : Reader (A × Tag.Bits)) (i : Fin 2) :
    ‖vector Q P i - vector Q V i‖ ≤ distance (normalizedLaw Q) P V := by
  have h : MemLp (Variation (signed P V)) 2 (normalizedLaw Q).toMeasure := by
    have hm : Measurable (Variation (signed P V)) :=
      Finset.measurable_sum _ fun b _ => ((P.measurable b).sub (V.measurable b)).abs
    refine MemLp.of_bound hm.aestronglyMeasurable 2 (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (variation_nonneg _ _)]
    exact discrepancy _ _
  refine (Lp.norm_toLp _ ((marker_mem Q P i).sub (marker_mem Q V i))).trans_le
    (lpNorm_mono_real h (fun ω => ?_))
  rw [Real.norm_eq_abs,Pi.sub_apply]
  exact marker_difference P V i ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
