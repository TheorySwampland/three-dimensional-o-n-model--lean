module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Axis.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Shrink

/-! Compare an ordinary polynomial with a nested polynomial at common
nodes. The coefficient in the output is that of formal composition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation

open Finset PowerSeries WordJet
open Actual.Ancestor
open Ancestor.Coordinate (read read_zero read_succ curve)
open Update.Power (extract weight)
open scoped Classical

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d n : ℕ}
    {a δ : ℝ}

theorem whole_read (n : ℕ) (p : E →L[ℝ] ℝ) (F : FormalMultilinearSeries ℝ X E) (x : X) :
    whole n (read 0 p F x) = readout n p F x := by
  rw [whole,sum_range_succ',read_zero,add_zero,readout]
  exact sum_congr rfl fun _ _ => read_succ ..

theorem curve_id (hn : 0 < n) (x : X) (t : ℝ) :
    curve n (FormalMultilinearSeries.id ℝ X 0) x t = t • x := by
  let z : Fin n := ⟨0,hn⟩
  rw [curve,sum_eq_single_of_mem z (mem_univ _)]
  · change t^1 • FormalMultilinearSeries.id ℝ X 0 1 (fun _ => x) = _
    rw [pow_one,FormalMultilinearSeries.id_apply_one]
  intro i _ hi
  have hh : i.val ≠ 0 := fun h => hi (Fin.ext h)
  rw [FormalMultilinearSeries.id_apply_of_one_lt ℝ X 0 (by omega : 1 < i.val+1),
    _root_.zero_apply,smul_zero]

def price (n d : ℕ) := ∑ j ∈ range (n^2+1), |Update.Power.weight (n^2) d j|

theorem estimate (hd : 0 < d) (hn : d ≤ n) (ha : 0 < a)
    (p : E →L[ℝ] ℝ) (F G : FormalMultilinearSeries ℝ X E)
    (T : FormalMultilinearSeries ℝ X X) (x : X)
    (h : ∀ j : ℕ, j ≤ n^2 →
      |readout n p F ((a*j) • x) - readout n p G (curve n T x (a*j))| ≤ δ) :
    a^d * |p (F d (fun _ => x)) - p (G.comp T d (fun _ => x))| ≤ price n d * δ := by
  let f := read 0 p F x - read 0 p (G.comp T) x
  let g := fun t : ℝ => read 0 p F (t • x) - read 0 p G (curve n T x t)
  have h₁ := Coordinate.comp F (FormalMultilinearSeries.id ℝ X 0) p 0 x n
  simp only [FormalMultilinearSeries.comp_id,curve_id (hd.trans_le hn)] at h₁
  have h₂ : Marginal.Grade.linked n (f,g) := h₁.sub (Coordinate.comp G T p 0 x n)
  have he := coefficient hn (Coordinate.Center.shrink_link h₂ a)
  change coeff d (PowerSeries.rescale a f) = extract (n^2) d (fun t => whole n (g (a*t))) at he
  have hv (t : ℝ) : whole n (g t) = readout n p F (t • x) - readout n p G (curve n T x t) := by
    rw [← whole_read,← whole_read]
    simp only [whole,g,map_sub,sum_sub_distrib]
  have hf : coeff d f = p (F d (fun _ => x)) - p (G.comp T d (fun _ => x)) := by
    simp only [f,map_sub,Coordinate.read,coeff_mk,ite_eq_right hd.ne']
  rw [← hf,← abs_of_pos (pow_pos ha d),← abs_mul,← coeff_rescale,he,extract,price,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  rw [smul_eq_mul,abs_mul,hv]
  exact mul_le_mul_of_nonneg_left (h j (mem_range_succ_iff.mp hj)) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation
end
