module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Exchange
import Mathlib.Tactic.Abel

/-! The two translation estimates give continuous differentiability in the
location of a tensor that separates two groups of probes by height. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter Metric QFTInfra.Foundation
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Table} {F : Entries} {D : ℝ} {p q : Probe}

private theorem Quadratic.mono {g : Point 2 → Point 2 → ℝ}
    {A : Point 2 → Point 2 → Point 2 →L[ℝ] ℝ} {r C D : ℝ}
    (h : Quadratic g A r C) (hle : C ≤ D) : Quadratic g A r D :=
  fun u v w hu hv hw => (h u v w hu hv hw).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

private theorem twoWord_diagonal (h : Samples b a z X F D) (hw : Realization S b a z Q)
    (hS : IsRawField S) (hD : 0 ≤ D) (M : Reflection Q) (ht : Curl.TensorLaw F)
    (hp : High p) (hq : High q) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun v => twoWord F p q i j v v) 0 := by
  obtain ⟨C,A,hC,hA⟩ := above_quadratic h hw hS hD M hp hq i j
  obtain ⟨E,B,_,hB⟩ := below_quadratic h hw hS hD M ht hp hq i j
  refine contDiffAt_diagonal (by norm_num : (0:ℝ) < 1/4) (hC.trans (le_max_left C E))
    (hA.mono (le_max_left C E)) (hB.mono (le_max_right C E)) ?_
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  rw [mem_ball_zero_iff,show (2:ℝ)*(1/4) = 1/2 by norm_num] at hu hv
  have hr := Reads.regular h.reads hw.fine (Fin.append p.label q.label)
    _ _ (separated_pair hp hq hu hv) i j
  exact (hr.comp (x := (u,v)) ((continuous_pair p q).continuousAt.prodMk
    continuousAt_const)).continuousWithinAt

theorem vertical (h : Samples b a z X F D) (hw : Realization S b a z Q)
    (hS : IsRawField S) (hD : 0 ≤ D) (M : Reflection Q) (ht : Curl.TensorLaw F)
    (hp : High p) (hq : High q) (i j : Fin 3) :
    ContDiffAt ℝ 1 (F (p.n+q.n) (Fin.append p.label q.label) (pair p q 0 0) i j) center := by
  have hd := twoWord_diagonal h hw hS hD M ht hp hq i j
  have hd' : ContDiffAt ℝ 1 (fun v => twoWord F p q i j v v) (center-center) := by
    rw [sub_self]
    exact hd
  have hc : ContDiffAt ℝ 1 (fun x => center - x) center := by fun_prop
  refine (hd'.comp center hc).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds center (show (0:ℝ) < 1/2 by norm_num)] with x hx
  have hn : ‖center-x‖ < 1/2 := by rwa [← dist_eq_norm,dist_comm]
  have he := Reads.translates h.reads hw.fine i j (Fin.append p.label q.label) _ _
    (separated_pair hp hq hn hn) (x-center)
  have hy : (fun k => pair p q (center-x) (center-x) k + (x-center)) = pair p q 0 0 := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      simp only [pair,lower,Fin.append_left,Fin.append_right] <;> abel
  rw [hy,add_sub_cancel] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
