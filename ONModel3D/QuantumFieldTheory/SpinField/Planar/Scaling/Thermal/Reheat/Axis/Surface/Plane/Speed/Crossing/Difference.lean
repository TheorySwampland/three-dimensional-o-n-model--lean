module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Difference

/-! Analytic continuation for ordered row readings and the physical jump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (count speed speed_pos speed_limit rowOn Framed nested nested_le)
open Lower.Crossing (R R_pos R_nat R_row R₀ R_atTop speed_lt_R)

open Complex (I)
open Set
open Lower.Crossing (Interpolated Passage rawPlus rawMinus raw_bound rawPlus_entire
  rawMinus_entire Near boundaryDifference boundary_inner evolution_eq_of_heat jump triple)

variable {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {V : Ultrafilter Index}
    (b : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s : ℕ} {u : ℝ}

include hW ht in
theorem row_passage (hX : ∀ᶠ i in U, ∃ B, Light.Plane.rowOn W X i B)
    (ξ η : sections (family b))
    (h : Interpolated U (R₀ t) s u (wholeSample b t W X Y ξ η s)) :
    Passage (nested U W : Filter Index) s u
      (rawPlus (latticeClock b t) X Y (push b ξ) (push b η) s)
      (rawMinus (latticeClock b t) X Y (push b ξ) (push b η) s) := by
  have hr := R_atTop (nested_le U hW) ht
  have hrow : Tendsto (fun p : Index => p.1) (nested U W) U :=
    tendsto_def.mpr fun D he => Light.Plane.eventually_nested.mpr
      ((show ∀ᶠ i in U, i ∈ D from he).mono fun _ hi => .of_forall fun _ => hi)
  have hc := sample_close (t := t) (Y := Y) b hW hX ξ η s s 1
  have h' : Interpolated (nested U W) (R t) s u
      (latticeSample b t X Y (push b ξ) (push b η) s) := by
    refine Interpolated.replace hr (h.reindex hrow) ?_ ?_
    · exact Near.symm ⟨1,one_pos,hc.mono fun _ hp _ hj hj' => (hp _ hj hj').1⟩
    · exact Near.symm ⟨1,one_pos,hc.mono fun _ hp _ hj hj' => (hp _ hj hj').2⟩
  have hs := raw_samples b (nested_le U hW) ht X Y (push b ξ) (push b η) s
  obtain ⟨B,_,hb⟩ := raw_bound (latticeClock b t) X Y (push b ξ) (push b η)
  refine h'.passage hr (le_max_left 1 B) (rawPlus_entire _ _ _ _ _ _)
    (rawMinus_entire _ _ _ _ _ _) ?_ ?_ ?_
  · intro i z hz hzs
    obtain ⟨hp,hm⟩ := hb s i z hz hzs
    exact ⟨hp.trans (le_max_right _ _),hm.trans (le_max_right _ _)⟩
  · exact ⟨1/2,half_pos one_pos,hs.mono fun _ hp _ hj hj' => (hp _ hj hj').1⟩
  · exact ⟨1/2,half_pos one_pos,hs.mono fun _ hp _ hj hj' => (hp _ hj hj').2⟩

theorem physical_difference {s : ℝ} (hV : (V : Filter Index) ≤ Light.mesh U)
    (hs : 0 < s) (hP : Framed V t P) (hQ : Framed V t Q)
    (hX : Light.Wave.On V P X) (hY : Light.Wave.On V Q Y)
    (x y : Hilbert b hV ht) :
    inner ℂ (realize b hV ht x)
      (boundaryDifference (latticeClock b t) V X Y s u (realize b hV ht y)) =
    plus b hV ht s (observe b hV ht X) (observe b hV ht Y) x y (u*I) -
      minus b hV ht s (observe b hV ht X) (observe b hV ht Y) x y (u*I) := by
  apply boundary_inner
  let F := plus b hV ht s (observe b hV ht X) (observe b hV ht Y) x y
  let G := minus b hV ht s (observe b hV ht X) (observe b hV ht Y) x y
  have hc := plus_continuous b hV ht s (observe b hV ht X) (observe b hV ht Y) x y
  have hd := minus_continuous b hV ht s (observe b hV ht X) (observe b hV ht Y) x y
  let p (a : ℝ) := (a:ℂ) + (u:ℂ)*I
  let q (a : ℝ) := (a:ℂ) + -((u:ℂ)*I)
  have hp₀ : Tendsto (fun a => F (p a)) (𝓝[>] (0:ℝ)) (𝓝 (F (u*I))) := by
    refine ((hc ((u:ℂ)*I) (by simp [hs.le])).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩ : Tendsto p _ _)
    · simpa [p] using (show Continuous p by unfold p; fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    filter_upwards [Ioo_mem_nhdsGT hs] with a ha
    simpa [p] using And.intro ha.1.le ha.2.le
  have hq₀ : Tendsto (fun a => G (-q a)) (𝓝[>] (0:ℝ)) (𝓝 (G (u*I))) := by
    refine ((hd ((u:ℂ)*I) (by simp [hs.le])).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩ : Tendsto (fun a => -q a) _ _)
    · simpa [q] using (show Continuous (fun a => -q a) by unfold q; fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    filter_upwards [Ioo_mem_nhdsGT hs] with a ha
    simpa [q] using And.intro ha.2.le ha.1.le
  have he := evolution_eq_of_heat (latticeClock b t) (clock b t) V
    (Light.Recover.digits_atTop hV) (fun _ h => latticeClock_heat b hV ht h)
  refine (hp₀.sub hq₀).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with a ha
  have hp : 0 < (p a).re := by simpa [p] using ha.1
  have hp' : (p a).re < s := by simpa [p] using ha.2
  have hq : 0 < (q a).re := by simpa [q] using ha.1
  have hq' : (q a).re < s := by simpa [q] using ha.2
  unfold F G
  rw [plus_heat b hV ht hp hp' hP hQ hX hY x y,
    minus_heat b hV ht hq hq' hP hQ hX hY x y,
    ← he (((s:ℂ)-p a)*I) (by simpa using sub_pos.mpr hp'),
    ← he (((s:ℂ)-q a)*I) (by simpa using sub_pos.mpr hq'),
    ← he (p a*I) (by simpa),← he (q a*I) (by simpa),← he (s*I) (by simpa)]
  simp only [jump,triple,sub_apply,inner_sub_right,mul_apply_eq_comp,p,q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
