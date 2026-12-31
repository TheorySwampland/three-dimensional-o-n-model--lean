module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive slit gives a second priced box of radius four
times its parameter, centered at a freely chosen late time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment

open Critical Filter NonGaussian
open Planar.Stress.Fixed (IsBoundedObservable)
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive
open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Lift atTime)
open Thermal.Exclusion.Delete.Exterior (Motion center radius_limit)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H) {s a : ℝ} {G : Motion P} {T : P.E →L[ℝ] P.E}
    (L : Lift (frame E.C G a) E.N a T)

omit [CompleteSpace P.E] in
theorem scaled_count {q : ℕ → ℕ} (hq : Tendsto (fun i => (q i : ℝ)/E.N i) u (𝓝 s)) :
    Tendsto (fun i => (E.mesh.spacing i).val * q i) u (𝓝 s) := by
  have h := E.setup.scale.mul hq
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [E.planes.top.eventually_gt_atTop 0] with k hk
  rw [mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

omit [CompleteSpace P.E] in
theorem slit_radius (ha : 0 < a) :
    Tendsto (fun i => (E.mesh.spacing i).val * radius a (E.N i)) u (𝓝 (4*a)) := by
  apply E.scaled_count
  have h := (tendsto_nat_ceil_mul_div_atTop (by positivity : 0 ≤ 2*a)).comp
    (tendsto_natCast_atTop_atTop.comp E.planes.top)
  rw [show 4*a = 2*(2*a) by ring]
  refine (h.const_mul 2).congr fun i => ?_
  simp only [Function.comp_apply,radius,size,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

def cut (s : ℝ) (i : ℕ) := ⌊s/(E.mesh.spacing i).val⌋₊

omit [CompleteSpace P.E] in
theorem cut_scale (hs : 0 < s) :
    Tendsto (fun i => (E.mesh.spacing i).val * E.cut s i) atTop (𝓝 s) :=
  (E.mesh.shift 0 s hs.le).scale

omit [CompleteSpace P.E] in
theorem cut_ratio (hs : 0 < s) :
    Tendsto (fun i => (E.cut s i : ℝ)/E.N i) u (𝓝 s) :=
  E.setup.ratio (E.cut_scale hs)

omit [CompleteSpace P.E] in
theorem slit_center (hs : 0 < s) :
    Tendsto (fun i => Planar.Stress.position (E.mesh.spacing i) (center (E.cut s i)))
      u (𝓝 (s • QFTInfra.CFT.axis 2)) := by
  have h := (E.cut_scale hs).mono_left E.setup.large
  refine (h.smul_const (QFTInfra.CFT.axis 2)).congr fun i => ?_
  funext k
  by_cases hk : k = 2
  · subst k
    simp [Planar.Stress.position,center,QFTInfra.CFT.axis]
  simp [Planar.Stress.position,center,QFTInfra.CFT.axis,hk]

def slitBox (ha : 0 < a) (hs : 0 < s) : Box u E.mesh.spacing where
  point := s • QFTInfra.CFT.axis 2
  size := 4*a
  bound := 1
  center i := center (E.cut s i)
  radius i := radius a (E.N i)
  read i := L.sample i
  tracks := E.slit_center hs
  scale := E.slit_radius ha
  steps := (radius_large ha E.planes.top).eventually_ge_atTop 2
  price := by
    filter_upwards [L.good] with i hi
    exact ⟨IsBoundedObservable.of_continuous (L.sample i).continuous,
      read_depends (L.width i) (L.kernel i),L.price i hi.2.2.2⟩

theorem slit_placed (ha : 0 < a) (hs : 0 < s) (i : ℕ) (σ : SpinConfiguration 2) :
    (E.slitBox L ha hs).placed i σ = atTime (E.cut s i) (L.sample i) σ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment
end
