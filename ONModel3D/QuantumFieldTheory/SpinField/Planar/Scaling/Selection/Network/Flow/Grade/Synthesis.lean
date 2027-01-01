module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template

/-! The same physical identification applies to the two template maps and hence to their pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

variable {B : Spacing} {u u' : Mark.Space ℝ} {v v' : Hall K δ}

namespace Tracks

theorem view_eq (h : Tracks K δ B u v) (x : Label) (τ : Spacing) :
    view (law K δ) (reverse x τ) u = reflected δ x τ * ⟪point K δ x,v⟫ := by
  simpa only [pow_zero,one_apply_eq_self] using h 0 x τ

theorem step (h : Tracks K δ B u v) :
    Tracks K δ B (Mark.radial ℝ B u) (radial K δ B.val v) := by
  intro n x τ
  simpa only [pow_succ,mul_apply_eq_comp] using h (n+1) x τ

theorem sub (h : Tracks K δ B u v) (h' : Tracks K δ B u' v') :
    Tracks K δ B (u-u') (v-v') := by
  intro n x τ
  rw [map_sub,map_sub,map_sub,inner_sub_right,mul_sub,h n,h' n]

theorem smul (h : Tracks K δ B u v) (c : ℝ) :
    Tracks K δ B (c • u) (c • v) := by
  intro n x τ
  rw [map_smul,map_smul,map_smul,real_inner_smul_right,smul_eq_mul,h n,mul_left_comm]

theorem sum {ι : Type} [Fintype ι] {a : ι → Mark.Space ℝ} {b : ι → Hall K δ}
    (h : ∀ i, Tracks K δ B (a i) (b i)) : Tracks K δ B (∑ i, a i) (∑ i, b i) := by
  intro n x τ
  rw [map_sum,map_sum,map_sum,inner_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i n x τ

end Tracks

variable (q : Layout F)

theorem Layout.column (s : Data Q K δ) (hB : 1 < F.ratio.val) (i : κ) :
    Tracks K δ F.ratio (Mark.column F ℝ i) (labels K δ (q.c δ i)) := by
  rw [Mark.column,labels,Layout.c,Perturb.list_apply]
  refine Tracks.sum fun j => ?_
  rw [q.lower,Layout.inward,mul_smul]
  exact (tracks_direct s hB (q.low j) F.ends.unit).smul (F.ends.right i j)

theorem Layout.row (h : Tracks K δ F.ratio u v) (i : κ) :
    Mark.row F (law K δ) i u = ⟪labels K δ (q.d δ i),v⟫ := by
  rw [Mark.row_apply,labels,Layout.d,Perturb.list_apply,sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [q.upper,h.view_eq,real_inner_smul_left,Layout.outward,mul_assoc]
  rfl

variable [Fintype κ]

theorem Layout.fill (s : Data Q K δ) (hB : 1 < F.ratio.val) (p : κ → ℝ) :
    Tracks K δ F.ratio (Mark.fill (Mark.column F ℝ) p)
      (Cut.synth (labels K δ ∘ q.c δ) p) := by
  rw [Mark.fill_apply,Cut.synth_apply]
  exact Tracks.sum fun i => (q.column s hB i).smul (p i)

omit [Fintype κ] in
theorem Layout.probe (h : Tracks K δ F.ratio u v) :
    Mark.top F (law K δ) u = Cut.probe (labels K δ ∘ q.d δ) v :=
  funext fun i => q.row h i

theorem Layout.gram (s : Data Q K δ) (hB : 1 < F.ratio.val) (p : κ → ℝ) :
    Mark.gram F (law K δ) p = Cut.gram (labels K δ) (q.c δ) (q.d δ) p :=
  q.probe (q.fill s hB p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
