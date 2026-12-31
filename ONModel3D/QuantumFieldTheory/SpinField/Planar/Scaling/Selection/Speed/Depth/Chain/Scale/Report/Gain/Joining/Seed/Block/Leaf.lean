module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Tilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Read the labels of a translated chart from the complete leaf table.
All unaffected factors still contribute through their conditional means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine group grouped grouped_mass child)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed (IsBoundedObservable)
open Joining.Experiment (Layout Rows Prices)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m L R : ℕ} {v : Site} {D : Layout m}
    {P : Sensor A 0 L} {r : Rows D A} {p : Prices D A}

def place (hv : ∀ i ∈ box R, v + i ∈ D.leaf) : ↥(box R) ↪ ↥D.leaf :=
  ⟨fun i => ⟨v+i.val,hv _ i.property⟩,
    fun _ _ h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))⟩

def logWeight (p : Prices D A) (i : Site) (a : Word A m) : ℝ :=
  if h : i ∈ D.leaf then Real.log (p.factor ⟨i,h⟩ a) else 0

def cell (r : Rows D A) (σ : Ω) (z : ↥D.leaf) :=
  Law.array fun d => r.sensor z d (LayerBridge.Exterior.read D.region σ)

def outer (r : Rows D A) (p : Prices D A) (e : ↥(box R) ↪ ↥D.leaf) (c : ℝ) (σ : Ω) :=
  (∏ z ∈ outside e, (cell r σ z).mean (p.factor z))/c

omit [Fintype A] in
theorem factor_pos (p : Prices D A) (z : ↥D.leaf) (a : Word A m) :
    0 < p.factor z a :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (p.bounds z a).1

omit [Fintype A] in
theorem exp_logWeight (p : Prices D A) (z : ↥D.leaf) (a : Word A m) :
    Real.exp (logWeight p z.val a) = p.factor z a := by
  rw [logWeight,dite_eq_left z.property,Real.exp_log (factor_pos _ _ _)]

omit [Fintype A] in
theorem exp_bound (p : Prices D A) (i : Site) (a : Word A m) :
    Real.exp (logWeight p i a) ∈ Set.Icc (1/2:ℝ) (3/2) := by
  by_cases h : i ∈ D.leaf
  · exact (exp_logWeight p ⟨i,h⟩ a).symm ▸ p.bounds ⟨i,h⟩ a
  rw [logWeight,dite_eq_right h,Real.exp_zero]
  norm_num

theorem cell_measurable (r : Rows D A) (z : ↥D.leaf) (a : Word A m) :
    Measurable (fun σ => (cell r σ z).mass a) :=
  Finset.measurable_fun_prod _ fun d _ =>
    (r.measurable z d (a d)).comp (LayerBridge.Exterior.continuous_read _).measurable

theorem outer_pos (r : Rows D A) (p : Prices D A) (e : ↥(box R) ↪ ↥D.leaf)
    {c : ℝ} (hc : 0 < c) (σ : Ω) : 0 < outer r p e c σ := by
  refine div_pos (prod_pos fun z _ => ?_) hc
  exact (by norm_num : (0:ℝ) < 1/2).trans_le
    (by simpa only [Law.mean_const] using
      (cell r σ z).mean_mono (f := fun _ => (1/2:ℝ)) (g := p.factor z) (fun a => (p.bounds z a).1))

theorem outer_bounded (r : Rows D A) (p : Prices D A) (e : ↥(box R) ↪ ↥D.leaf)
    {c : ℝ} (hc : 0 < c) : IsBoundedObservable (outer r p e c) := by
  refine ⟨(Finset.measurable_fun_prod _ fun z _ => Finset.measurable_fun_sum _ fun a _ =>
    (cell_measurable r z a).mul measurable_const).div_const _,
    (∏ _z ∈ outside e, (3/2:ℝ))/c,fun σ => ?_⟩
  rw [abs_of_pos (outer_pos _ _ _ hc _)]
  refine div_le_div_of_nonneg_right (prod_le_prod₀ (fun z _ => ?_) (fun z _ => ?_)) hc.le
  · exact (cell r σ z).mean_nonneg fun a => (factor_pos _ _ _).le
  exact (cell r σ z).mean_le fun a => (p.bounds _ a).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract
end
