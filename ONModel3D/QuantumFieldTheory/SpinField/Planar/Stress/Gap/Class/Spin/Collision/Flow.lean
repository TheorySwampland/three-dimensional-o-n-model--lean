module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart

/-! Changing the center of the collision translates the spectator by
the short displacement. The shell equation controls this change with
the original, possibly unprojected labels in both passive slots. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Realization

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Construction Construction.ContactGrid
open Class.Spin (ShiftLimit)
open Class.Spin.ShellFlow (Stationary stationary moving sample)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} (F : Realization P Δ B)

theorem shiftLimit_project {x y : E} (hx : F.action.Primary 3 (P.project x))
    (hy : F.action.Primary 3 (P.project y)) :
    ShiftLimit F.kernel F.stress (F.point x) (F.point y) := by
  have he : Stationary F.kernel F.stress (F.point x) (F.point y) :=
    fun _ _ hw hi => stationary F hx hy hw hi
  intro i j r u v hr hu hv
  let w : Point 2 := axis 2
  have hw : w ≠ 0 := WardFlux.Chart.axis_ne 2
  have hp : Tendsto (fun k => r k • u k) atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_nhdsWithin_iff.mp hr).1.smul hu
  have hz : Tendsto (fun k => w + r k • u k) atTop (𝓝 w) := by
    simpa only [add_zero] using hp.const_add w
  have hl := moving F.joint he hv hw hu (tendsto_const_nhds (x := w)) hz hr
  refine (tendsto_pi_nhds.mp hl (i,j)).congr' ?_
  have hn := hp.neg
  rw [neg_zero] at hn
  filter_upwards [hr.eventually self_mem_nhdsWithin,hu.eventually_ne hv,
    hn.eventually_ne hw.symm] with k hk hk' hk''
  let p := r k • u k
  have hne : p ≠ 0 := smul_ne_zero (show 0 < r k from hk).ne' hk'
  have hi : Function.Injective (![0,-p,w] : Config 2 3) :=
    Geometry.injective_three (neg_ne_zero.mpr hne).symm hw.symm hk''
  have ho := F.joint.offset P.free F.readings.growing ![F.stress (i,j),F.point x,F.point y] hi p
  have hmove : (fun a => (![0,-p,w] : Config 2 3) a + p) = ![p,0,w+p] := by
    funext a
    fin_cases a <;> simp
  rw [hmove] at ho
  change r k ^ 3 * F.kernel 3 ![F.stress (i,j),F.point x,F.point y] ![p,0,w] -
    r k ^ 3 * F.kernel 3 ![F.stress (i,j),F.point x,F.point y] ![p,0,w+p] = _
  rw [ho,mul_sub]

theorem shiftLimit {x y : P.carrier} (hx : F.action.Primary 3 x)
    (hy : F.action.Primary 3 y) :
    ShiftLimit F.kernel F.stress (F.point x) (F.point y) :=
  F.shiftLimit_project (by rwa [P.project_val]) (by rwa [P.project_val])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Realization
end
