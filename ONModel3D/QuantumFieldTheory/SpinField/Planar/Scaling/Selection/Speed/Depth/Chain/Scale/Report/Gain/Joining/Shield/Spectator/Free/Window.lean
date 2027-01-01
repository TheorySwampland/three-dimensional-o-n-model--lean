module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.PixelTest
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
public import IsingI.Dilation
import Mathlib.Tactic.Positivity

/-! Approximate every raw window by tests strictly inside the very same pixel. Dilation from above acts on both spin components together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open MeasureTheory Critical Reference
open Filter
open scoped Classical Topology
open QFTInfra.Foundation (Point)
open Translation.Placement (Decoder Index tests finer ancestor evaluation factor Outer)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Recovery.Strong.Magnetic (info)
open Recovery.Smooth.Exterior.Ball (values)

variable {B C : Type} [Fintype B] [Fintype C] {m n k N : ℕ} {z : Site}
    {O : Set (Point 2)} {μ : FieldLaw 2} {Z : Finset Site} {R : Reader C}
    {Δ : ℝ} {p : Decoder Index B} {d : Outer μ R k N Z}


def openPixel (m n : ℕ) (z : Site) : Set (Point 2) :=
  {x | ‖(width m:ℝ)^n • x - embed z‖ < 1/2}

theorem vector_pull {r : ℕ → Spacing} (hle : ∀ j, 1 ≤ (r j).val)
    (ht : Tendsto (fun j => (r j).val) atTop (𝓝 1)) (f : SpinTest 2) :
    Tendsto (fun j => Dilation.pull (r j) f) atTop (𝓝 f) := by
  let L (j : ℕ) : RealTest →L[ℝ] RealTest :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space (r j))
  have hh : Tendsto L atTop (𝓝 (ContinuousLinearMap.id ℝ RealTest)) :=
    IsingI.tendsto_dilateTest (fun j => (r j).property) hle ht
  let C (i : Fin 2) : RealTest →L[ℝ] SpinTest 2 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  have hi (i : Fin 2) : Tendsto (fun j => C i (L j (projectTest (N := 2) i f))) atTop
      (𝓝 (componentTest (N := 2) i (projectTest (N := 2) i f))) :=
    ((C i).continuous.tendsto _).comp
      (((continuous_eval_const (projectTest (N := 2) i f)).tendsto _).comp hh)
  have hs := tendsto_finsetSum Finset.univ (fun i _ => hi i)
  erw [sum_component_project f] at hs
  exact hs.congr fun j => sum_component_project (Dilation.pull (r j) f)

def insidePixel (m n : ℕ) (z : Site) (i : Index) (r : Spacing) : SpinTest 2 :=
  (Dilation.pull (wide m))^[n] (Reference.translate z (Dilation.pull r i.val))

theorem insidePixel_apply (m n : ℕ) (z : Site) (i : Index) (r : Spacing) (x : Point 2) :
    insidePixel m n z i r x = i.val (r.val • ((width m:ℝ)^n • x - embed z)) := by
  induction n generalizing x with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [insidePixel,Function.iterate_succ_apply',pow_succ,mul_smul]
    exact ih _

theorem insidePixel_support (m n : ℕ) (z : Site) (i : Index) {r : Spacing} (hr : 1 < r.val) :
    tsupport ⇑(insidePixel m n z i r) ⊆ openPixel m n z := by
  have h : tsupport ⇑(insidePixel m n z i r) ⊆
      {x | ‖r.val • ((width m:ℝ)^n • x - embed z)‖ ≤ 1/2} := by
    refine closure_minimal ?_ (isClosed_le
      (show Continuous fun x : Point 2 => ‖r.val • ((width m:ℝ)^n • x - embed z)‖ by fun_prop)
      continuous_const)
    intro x hx
    change insidePixel m n z i r x ≠ 0 at hx
    rw [insidePixel_apply] at hx
    exact Classical.byContradiction fun hn => hx (i.property.2 _ hn)
  intro x hx
  have hx' : ‖r.val • ((width m:ℝ)^n • x - embed z)‖ ≤ 1/2 := h hx
  rw [norm_smul_of_nonneg r.property.le] at hx'
  exact lt_of_mul_lt_mul_left
    (hx'.trans_lt (lt_mul_of_one_lt_left (by norm_num) hr)) r.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
