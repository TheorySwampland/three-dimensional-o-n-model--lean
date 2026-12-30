module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Summing the cost of shifts of size at most the scale of a stress
template gives a bound linear in the distance, uniformly as the scale tends
to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (slide slide_place shifted_price place_place)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Column

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

variable {s e L : ℝ}

/-- Subdivide the segment from negative to positive height s. -/
private theorem pieces {d : ℝ} (hs : 0 < s) (he : 0 < e) (hes : e ≤ s) (hd : 0 < d) :
    ∃ n : ℕ, ∃ u : ℝ, 0 < u ∧ u ≤ d*e ∧ n*u = 2*s ∧ n*e ≤ (2/d+1)*s := by
  let n := ⌈2*s/(d*e)⌉₊
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  refine ⟨n,2*s/n,by positivity,?_,mul_div_cancel₀ _ hn.ne',?_⟩
  · rw [div_le_iff₀ hn,mul_comm (d*e)]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil (2*s/(d*e)))
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ 2*s/(d*e) by positivity)).le he.le
    refine h.trans ?_
    rw [add_mul,one_mul,show 2*s/(d*e)*e = 2/d*s by field_simp,add_mul,one_mul]
    exact add_le_add le_rfl hes

theorem walk (X : Column g) (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ k {e s : ℝ}, 0 < e → e ≤ s → s < L/64 →
      Table.Priced hν g.F g.p g.Q
        (Table.place (-(s • QFTInfra.CFT.axis 0)) (X.entry k e) - Table.place (s • QFTInfra.CFT.axis 0) (X.entry k e)) L (A*s) := by
  obtain ⟨C,hC,h⟩ := shifted_price hν
  obtain ⟨hd,hd',hM,_⟩ := X.templates.size
  let D := C*(X.M/(L/8)^(4:ℝ))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*(2/X.step+1),by positivity,fun k {e s} he hes hsL => ?_⟩
  have hs := he.trans_le hes
  obtain ⟨n,u,hu,hue,hn,hnum⟩ := pieces hs he hes hd
  let v (i : ℕ) : Location := ((i:ℝ)*u-s) • QFTInfra.CFT.axis 0
  let P := X.entry k e
  let f (i : ℕ) := Table.place (v i) P
  have hu' : u ≤ e := hue.trans (mul_le_of_le_one_left he.le hd')
  have h₀ : 2*e < L/16 := by linarith only [hes,hsL,hL]
  have h₁ : 2*e < L/8 := by linarith only [hL,h₀]
  have hP : P ∈ Clean (ball 0 (L/8)) := X.clean k he h₁
  have hP' : slide 0 u P ∈ Clean (ball 0 (L/8)) := by
    refine clean_mono ?_ (clean_place (u • QFTInfra.CFT.axis 0) (X.clean k he h₀))
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,QFTInfra.CFT.axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg hu.le]
    linarith only [hx,hu',h₀,hL]
  have hstep : Table.Priced hν g.F g.p g.Q (slide 0 u P - P) (L/8) (X.M*e/(L/8)^(4:ℝ)) := by
    have h₃ := X.templates.slope k 0 0 e he (u/e)
      ⟨(div_pos hu he).le,(div_le_iff₀ he).mpr hue⟩ (L/8) h₁
    rw [div_mul_cancel₀ _ he.ne'] at h₃
    exact h₃
  have hinc (i : ℕ) (hi : i < n) : Table.Priced hν g.F g.p g.Q (f (i+1) - f i) L (D*e) := by
    have hv : ‖v i‖ < L/2 := by
      unfold v
      rw [norm_smul,QFTInfra.CFT.axis,Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs]
      have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hi.le) hu.le
      have hpos : 0 ≤ (i:ℝ)*u := by positivity
      rw [abs_lt]
      constructor <;> linarith only [hi',hpos,hn,hsL,hL]
    have h₂ := h g.cluster hL hv (Submodule.sub_mem _ hP' hP) hstep
    have hv' : u • (QFTInfra.CFT.axis 0 : Location) + v i = v (i+1) := by
      unfold v
      rw [← add_smul]
      congr 1
      push_cast
      ring
    rw [map_sub,slide_place,place_place,hv'] at h₂
    exact h₂.mono (le_of_eq (by unfold D; ring))
  have htotal (i : ℕ) (hi : i ≤ n) : Table.Priced hν g.F g.p g.Q (f i - f 0) L (D*((i:ℝ)*e)) := by
    induction i with
    | zero =>
      rw [sub_self,Nat.cast_zero,zero_mul,mul_zero]
      exact Traction.priced_zero g.raw g.probe g.cluster hL
    | succ i ih =>
      have h₃ := (hinc i hi).add (ih (Nat.le_of_succ_le hi))
      rw [sub_add_sub_cancel] at h₃
      exact h₃.mono (le_of_eq (by push_cast; ring))
  have hfin := (htotal n le_rfl).smul (-1)
  have hzero : v 0 = -(s • QFTInfra.CFT.axis 0) := by simp [v]
  have hend : v n = s • QFTInfra.CFT.axis 0 := by unfold v; rw [hn,show 2*s-s = s by ring]
  rw [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] at hfin
  unfold f at hfin
  rw [hzero,hend] at hfin
  exact hfin.mono ((mul_le_mul_of_nonneg_left hnum hD.le).trans_eq (mul_assoc _ _ _).symm)

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
