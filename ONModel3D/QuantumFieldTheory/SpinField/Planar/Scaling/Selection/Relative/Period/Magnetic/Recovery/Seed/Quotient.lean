module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Error
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrate the class detected by remote tests. No measurable choice of small representatives is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Local.Grid (selected tile point cover step)
open scoped Topology Classical symmDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point 2)} {a b C : ℝ}

variable (P : I → E →L[ℝ] ℝ)

def unseen : Submodule ℝ E := ⨅ i, (P i).ker

theorem mem_unseen {x : E} : x ∈ unseen P ↔ ∀ i, P i x = 0 :=
  Submodule.mem_iInf (fun i => (P i).ker)

instance closed_unseen : IsClosed (unseen P : Set E) := by
  rw [unseen,Submodule.coe_iInf]
  exact isClosed_iInter fun i => (P i).isClosed_ker

abbrev Viewed := E ⧸ unseen P

def view : E →L[ℝ] Viewed P := (unseen P).mkQL

theorem view_norm (x : E) : ‖view P x‖ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le _ _

theorem view_eq {x y : E} : view P x = view P y ↔ ∀ i, P i x = P i y := by
  rw [← sub_eq_zero,← map_sub]
  change Submodule.Quotient.mk (x-y) = (0 : Viewed P) ↔ _
  rw [Submodule.Quotient.mk_eq_zero,mem_unseen]
  simp only [map_sub,sub_eq_zero]

theorem view_le {x y : E} (h : ∀ i, P i x = P i y) (hy : ‖y‖ ≤ C) :
    ‖view P x‖ ≤ C := by
  rw [(view_eq P).mpr h]
  exact (view_norm P y).trans hy

def probe (i : I) : Viewed P →L[ℝ] ℝ :=
  (unseen P).liftQL (P i) (iInf_le _ i)

theorem probe_apply (i : I) (x : E) : probe P i (view P x) = P i x := rfl

theorem separate {x y : Viewed P} (h : ∀ i, probe P i x = probe P i y) : x = y := by
  obtain ⟨u,rfl⟩ := (unseen P).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (unseen P).mkQ_surjective y
  exact (view_eq P).mpr h

theorem small {x : ℕ → E} (h : Summable fun n => ‖view P (x n)‖) : Small (unseen P) x := by
  have hh (n : ℕ) := Submodule.Quotient.norm_mk_lt (view P (x n))
    (show 0 < (1/2:ℝ)^n by positivity)
  choose y he hb using hh
  refine ⟨y,Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).le)
    (h.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))),fun n => ?_⟩
  rw [mem_unseen]
  intro i
  rw [map_sub,sub_eq_zero]
  exact ((view_eq P).mp (he n).symm) i

theorem integrate [CompleteSpace E] {f : Point 2 → E} {t : E}
    (h : IntegrableOn (view P ∘ f) S)
    (ht : ∀ i, P i t = ∫ x in S, P i (f x)) :
    view P t = ∫ x in S, view P (f x) := by
  refine separate P fun i => ?_
  rw [probe_apply,ht]
  exact (probe P i).integral_comp_comm h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
