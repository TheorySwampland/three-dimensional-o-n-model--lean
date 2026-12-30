module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Tube
public import UniqueCFT.Conformal.Pressure.Cost.Heat
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive time leaves room to move in any real translation direction.
Write that direction as a difference of two future axes. Split the
available heat along them and move the two sides of the pairing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

open Equator.Rigid.Special.Axis.Dilation
open UniqueCFT.Diamond.Domain (TubeAxis vertical)
open UniqueCFT.Entropy.Pressure (heat heat_product)
open UniqueCFT.Geometry.Wedge (Point Translation Motion)
open UniqueCFT.Modular.Inclusion (Ground)
open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

private theorem split (S : Space G T R) (v : Point) :
    ∃ (p q : Point) (c : ℝ), Future T p ∧ Future T q ∧ q+p = unit ∧ c • (p-q) = v := by
  obtain ⟨a,b,d,rfl⟩ := Axes.onto v
  let c := 1 + |a| + |b| + |d|
  have hc : 0 < c := by unfold c; positivity
  let r (x : ℝ) := (c+x)/(2*c)
  let s (x : ℝ) := (c-x)/(2*c)
  have hp (x) (h : |x| < c) : 0 < r x ∧ 0 < s x := by
    have h' := abs_lt.mp h
    exact ⟨div_pos (by linarith) (by positivity),div_pos (by linarith) (by positivity)⟩
  have ha := hp a (by unfold c; linarith [abs_nonneg b,abs_nonneg d])
  have hb := hp b (by unfold c; linarith [abs_nonneg a,abs_nonneg d])
  have hd := hp d (by unfold c; linarith [abs_nonneg a,abs_nonneg b])
  refine ⟨Axes.point (r a) (r b) (r d),Axes.point (s a) (s b) (s d),c,
    (S.future_first.smul ha.1).add
      ((S.future_second.smul hb.1).add (S.future_third.smul hd.1)),
    (S.future_first.smul ha.2).add
      ((S.future_second.smul hb.2).add (S.future_third.smul hd.2)),?_,?_⟩
  · have he (x) : s x + r x = 1 := by unfold r s; field_simp; ring
    rw [Axes.point_add,he,he,he,Axes.point_diag,one_smul]
  simp only [Axes.point_eq,Prod.smul_mk,Prod.mk_sub_mk,smul_eq_mul,r,s]
  ext <;> field_simp <;> ring

private theorem axis (A : TubeAxis E) {s : ℝ} (hs : 0 < s) (x : E) (c t : ℝ) :
    AnalyticAt ℝ (fun r : ℝ => A.act (vertical s + ↑(c*r)) x) t := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : AnalyticAt ℂ (fun z => A.act z x) (vertical s + ↑(c*t)) :=
    (A.upper x).hol.analyticOnNhd ho _ (by simpa [vertical] using hs)
  have hh : AnalyticAt ℝ (fun z => A.act z x) (vertical s + ↑(c*t)) :=
    hd.restrictScalars
  have hm : AnalyticAt ℝ (fun r : ℝ => c*r) t :=
    analyticAt_const.mul analyticAt_id
  have hf : AnalyticAt ℝ (fun r : ℝ => vertical s + ↑(c*r)) t :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt _).comp hm)
  exact hh.comp (f := fun r : ℝ => vertical s + ↑(c*r)) hf

private theorem split_pair (S : Space G T R) {s : ℝ} (hs : 0 < s)
    {A B : TubeAxis E} {p q : Point} (ha : Continues A (along T p))
    (hb : Continues B (along T q)) (hq : q+p = unit) (x y : E) (r : ℝ) :
    ⟪x,T.op (r • (p-q)) (heat S.clock s y)⟫_ℂ =
      ⟪B.act (vertical s + r) x,A.act (vertical s + r) y⟫_ℂ := by
  have hz : 0 ≤ (vertical s).im := by simpa [vertical] using hs.le
  have he (t : ℝ) (z : E) : S.clock.act t z = B.act t (A.act t z) := by
    rw [S.clock_continues,hb,ha,along_apply,along_apply,along_apply,← hq,smul_add,T.add]
    rfl
  rw [hb.add_real hz,ha.add_real hz,← hb.symmetric hs.le]
  change _ = ⟪T.op (r • q) x,heat B s (heat A s (T.op (r • p) y))⟫_ℂ
  rw [← heat_product he hs.le]
  have hc : heat S.clock s (T.op (r • p) y) = T.op (r • p) (heat S.clock s y) :=
    S.heat_translation hs.le _ _
  rw [hc]
  let V := LinearIsometry.mk (T.op (r • q)).toLinearMap
    (fun z => (T.iso _).norm_map_of_map_zero (map_zero _) z)
  rw [← V.inner_map_map x]
  have hv (z : E) : V (T.op (r • (p-q)) z) = T.op (r • p) z := by
    have hp' := DFunLike.congr_fun (T.add (r • q) (r • (p-q))) z
    rw [← smul_add,add_sub_cancel] at hp'
    exact hp'.symm
  rw [hv]
  rfl

theorem transverse (S : Space G T R) {s : ℝ} (hs : 0 < s)
    (v : Point) (x y : E) (t : ℝ) :
    AnalyticAt ℝ (fun r : ℝ => (⟪x,T.op (r • v) (heat S.clock s y)⟫_ℂ).re) t := by
  obtain ⟨p,q,c,⟨A,ha⟩,⟨B,hb⟩,hq,rfl⟩ := split S v
  have ha' : Continues A (along T p) := ha
  have hb' : Continues B (along T q) := hb
  simp only [smul_smul,mul_comm _ c,split_pair S hs ha' hb' hq]
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  exact ((innerSL ℝ (E := E)).analyticAt_bilinear _).comp
    ((axis B hs x c t).prod (axis A hs y c t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
