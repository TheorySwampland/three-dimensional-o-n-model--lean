module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Jump

/-! The ambient weak boundary difference recovers the ordered physical readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter MeasureTheory StatisticalMechanics
open Light (Index Patch)
open Light.Plane (Hilbert time clock Framed observe realize push family nested nested_le)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s : ℝ} {u : ℝ}

open Complex (I)
open scoped Topology

theorem physical_difference (hV : (V : Filter Index) ≤ Light.mesh U)
    (hs : 0 < s) (hP : Framed V t P) (hQ : Framed V t Q)
    (hX : Light.Wave.On V P X) (hY : Light.Wave.On V Q Y)
    (x y : Hilbert hν hV ht) :
    inner ℂ (realize hν hV ht x)
      (boundaryDifference (latticeClock hν t) V X Y s u (realize hν hV ht y)) =
    plus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y (u*I) -
      minus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y (u*I) := by
  apply boundary_inner
  let F := plus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y
  let G := minus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y
  have hc := plus_continuous hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y
  have hd := minus_continuous hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y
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
  have he := evolution_eq_of_heat (latticeClock hν t) (clock hν t) V
    (Light.Recover.digits_atTop hV) (fun _ h => latticeClock_heat hν hV ht h)
  refine (hp₀.sub hq₀).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with a ha
  have hp : 0 < (p a).re := by simpa [p] using ha.1
  have hp' : (p a).re < s := by simpa [p] using ha.2
  have hq : 0 < (q a).re := by simpa [q] using ha.1
  have hq' : (q a).re < s := by simpa [q] using ha.2
  unfold F G
  rw [plus_heat hν hV ht hp hp' hP hQ hX hY x y,
    minus_heat hν hV ht hq hq' hP hQ hX hY x y,
    ← he (((s:ℂ)-p a)*I) (by simpa using sub_pos.mpr hp'),
    ← he (((s:ℂ)-q a)*I) (by simpa using sub_pos.mpr hq'),
    ← he (p a*I) (by simpa),← he (q a*I) (by simpa),← he (s*I) (by simpa)]
  simp only [jump,triple,sub_apply,inner_sub_right,mul_apply_eq_comp,p,q]

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
