module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Two smooth cutoffs on opposite sides of a coordinate plane. The
remaining window lies in the strip of half-width twice the gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Collision QFTInfra.Foundation Real
open scoped ContDiff

private noncomputable def gate (r t : ℝ) := smoothTransition (t / r - 1)

private theorem gate_zero {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) : gate r t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hr).mpr ht))

private theorem gate_one {r t : ℝ} (hr : 0 < r) (ht : 2*r ≤ t) : gate r t = 1 := by
  apply smoothTransition.one_of_one_le
  linarith only [(le_div_iff₀ hr).mpr ht]

private theorem gate_add {r : ℝ} (hr : 0 < r) (t : ℝ) :
    gate r t + gate r (-t) = gate r |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht,gate_zero hr ((neg_nonpos.mpr ht).trans hr.le),add_zero]
  · rw [abs_of_nonpos ht,gate_zero hr (ht.trans hr.le),zero_add]

private noncomputable def part {g : RealTest} (hg : Window g) {d : Point 2 → ℝ}
    (hd : ContDiff ℝ ∞ d) (r : ℝ) : RealTest :=
  (hg.1.mul_left (f := fun y => gate r (d y))).toSchwartzMap
    ((smoothTransition.contDiff.comp ((hd.div_const r).sub contDiff_const)).mul (g.smooth ⊤))

private theorem part_window {g : RealTest} (hg : Window g) {d : Point 2 → ℝ}
    (hd : ContDiff ℝ ∞ d) (r : ℝ) : Window (part hg hd r) :=
  ⟨hg.1.mul_left (f := fun y => gate r (d y)),
    fun y => mul_nonneg (smoothTransition.nonneg _) (hg.2 y)⟩

theorem cut_at (x : Point 2) (i : Fin 3) {g : RealTest} (hg : Window g) {r : ℝ} (hr : 0 < r) :
    ∃ u v s : RealTest, Above x i u ∧ Below x i v ∧ Window s ∧ (∀ y, s y ≤ g y) ∧
      g = u + v + s ∧ ∀ y, 2*r ≤ |y i - x i| → s y = 0 := by
  let d (y : Point 2) := y i - x i
  have hd : ContDiff ℝ ∞ d := (contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const
  let u := part hg hd r
  let v := part hg hd.neg r
  have hu : Window u := part_window hg hd r
  have hv : Window v := part_window hg hd.neg r
  have he (y : Point 2) : (u+v) y = gate r |d y| * g y := by
    change gate r (d y) * g y + gate r (-d y) * g y = _
    rw [← add_mul,gate_add hr]
  refine ⟨u,v,g-(u+v),⟨hu,x i + r,by linarith,?_⟩,⟨hv,x i - r,by linarith,?_⟩,
    ⟨hg.1.sub (hu.1.add hv.1),?_⟩,?_,?_,?_⟩
  · intro y hy
    have hh : r < y i - x i := by
      refine lt_of_not_ge fun hn => hy ?_
      change gate r (y i - x i) * g y = 0
      rw [gate_zero hr hn,zero_mul]
    linarith only [hh]
  · intro y hy
    have hh : r < -(y i - x i) := by
      refine lt_of_not_ge fun hn => hy ?_
      change gate r (-(y i - x i)) * g y = 0
      rw [gate_zero hr hn,zero_mul]
    linarith only [hh]
  · intro y
    apply sub_nonneg.mpr
    rw [he]
    exact mul_le_of_le_one_left (hg.2 y) (smoothTransition.le_one _)
  · exact fun y => sub_le_self _ (add_nonneg (hu.2 y) (hv.2 y))
  · abel
  · intro y hy
    change g y - (u+v) y = 0
    rw [he,gate_one hr hy,one_mul,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
