module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Private
import Mathlib.Tactic.Linarith

/-! Recover each individual exterior amplitude on the reflected
record, with a fixed bound on every extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open UniqueCFT.Report (Law)
open Planar.Recovery.Letter (Word)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}
    {Δ τ : ℝ} {w : Site → Word A m → ℝ}

def removed (Z : Finset Site) (v : Site) (r : ℕ) :=
  (univ : Finset ↥Z).filter fun i => i.val ∈ StatisticalMechanics.move v (box r)

theorem entry_outside (hv : ∀ i ∈ box r, v+i ∈ Z ∪ box N)
    {i : ↥Z} (hi : i ∉ removed Z v r) :
    (⟨i.val,mem_union_left _ i.property⟩ : ↥(Z ∪ box N)) ∈ Extract.outside (position hv) := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨j,_,he⟩ := mem_image.mp h
  have hj : v+j.val = i.val := congrArg Subtype.val he
  exact hi (mem_filter.mpr ⟨mem_univ _,hj ▸ (mem_move v j.val).mpr j.property⟩)

theorem one_read (Δ : ℝ) (h : Tight Y) (d : Outer μ Y n N Z)
    (hm : 2*(width R:ℝ) + ‖v‖ ≤ margin n) (hr : 2*width R+1 ≤ r)
    (hv : ∀ i ∈ box r, v+i ∈ Z ∪ box N)
    (hw : ∀ i a, w i a ∈ Set.Icc (1/2:ℝ) (3/2)) (i : ↥Z) :
    ∃ f : (Probe → ℝ) → ℝ, Measurable f ∧ (∀ y, ‖f y‖ ≤ 1/2) ∧
      ∀ _ : i ∉ removed Z v r, ∀ ω,
      1 + f (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) =
        ((install d).read (shrink Δ m ω) i.val).mean (w i.val) := by
  by_cases hi : i ∈ removed Z v r
  · exact ⟨fun _ => 0,measurable_const,by intro y; norm_num,fun h => False.elim (h hi)⟩
  let b := fun ω => ((install d).read ω i.val).mean (w i.val)
  have hb : Measurable[information (Inversion.outside v R)] b := by
    let : MeasurableSpace (Field 2) := information (Inversion.outside v R)
    exact Finset.measurable_fun_sum _ fun a _ =>
      (Inversion.remains h d hm hr hv _ (entry_outside hv hi) a).mul measurable_const
  obtain ⟨f,hf,he⟩ := Planar.Recovery.Smooth.Exterior.Ball.factor hb
  let g := fun y => max (1/2) (min (3/2) (f (Inversion.decode Δ m R v y)))
  refine ⟨fun y => g y - 1,(measurable_const.max
    (measurable_const.min (hf.comp (Inversion.measurable_decode ..)))).sub
      measurable_const,?_,?_⟩
  · intro y
    have hu : 1/2 ≤ g y := le_max_left _ _
    have hl : g y ≤ 3/2 := max_le (by norm_num) (min_le_left _ _)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hu,hl]
  intro _ ω
  rw [add_comm,sub_add_cancel]
  unfold g
  have hh := congrFun he (shrink Δ m ω)
  rw [Function.comp_apply] at hh
  rw [Inversion.decode_center,← hh]
  have hl : 1/2 ≤ b (shrink Δ m ω) := by
    refine (Law.mean_const ((install d).read (shrink Δ m ω) i.val) ((1:ℝ)/2)).symm.trans_le ?_
    exact Law.mean_mono _ fun x => (hw _ x).1
  have hu : b (shrink Δ m ω) ≤ 3/2 := Law.mean_le _ fun x => (hw _ x).2
  rw [min_eq_right hu,max_eq_right hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! The actual sheet has one variable per priced site. All private
padding cancels before the compatible-family expansion. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open UniqueCFT.Report (Law)
open Planar.Recovery.Letter (Word)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}
    {Δ τ : ℝ} {w : Site → Word A m → ℝ}

def kept (Z : Finset Site) (v : Site) (r : ℕ) := univ \ removed Z v r

variable [MeasurableSpace A] {T : Translation.Tilt (Word A m)}
    {B : Reference.Sensor (Field 2) (Word A m)}

theorem on_sites (T : Translation.Tilt (Word A m)) (τ : ℝ)
    (B : Reference.Sensor (Field 2) (Word A m)) (ω : Field 2) :
    active T τ B v r ω =
      ∏ i ∈ kept T.zone v r, (B.read ω i.val).mean (fun x => (1+T.u i.val x τ).re) := by
  let e := fun i : ↥T.zone => i.val
  have hs : T.zone \ StatisticalMechanics.move v (box r) = (kept T.zone v r).image e := by
    ext i
    constructor
    · intro hi
      obtain ⟨hz,hz'⟩ := mem_sdiff.mp hi
      exact mem_image.mpr ⟨⟨i,hz⟩,by simp [kept,removed,hz'],rfl⟩
    intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨j.property,fun h => (mem_sdiff.mp hj).2
      (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [active,hs,prod_image (show Set.InjOn e _ from Subtype.val_injective.injOn)]

theorem sheet (Δ : ℝ) (h : Tight Y) (d : Outer μ Y n N T.zone)
    (hm : 2*(width R:ℝ) + ‖v‖ ≤ margin n) (hr : 2*width R+1 ≤ r)
    (hv : ∀ i ∈ box r, v+i ∈ T.zone ∪ box N)
    (hw : ∀ i a, (1+T.u i a τ).re ∈ Set.Icc (1/2:ℝ) (3/2)) :
    ∃ a : Sheet ↥T.zone, a.M = 1/2 ∧
      (∀ i ∈ kept T.zone v r, ∀ ω,
        1 + a.read i (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) =
        ((install d).read (shrink Δ m ω) i.val).mean (fun x => (1+T.u i.val x τ).re)) ∧
      ∀ ω, active T τ (install d) v r (shrink Δ m ω) =
        a.pay (kept T.zone v r) (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) := by
  choose f hf hb he using one_read Δ h d hm hr hv
    (w := fun i x => (1+T.u i x τ).re) hw
  refine ⟨⟨f,1/2,hf,hb⟩,rfl,fun i hi => he i (mem_sdiff.mp hi).2,?_⟩
  intro ω
  rw [on_sites,Sheet.pay]
  exact prod_congr rfl fun i hi => (he i (mem_sdiff.mp hi).2 ω).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Compute the real constant term on the original magnetic field.
It is the integral of the full product of conditional prices. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open UniqueCFT.Report (Law)
open Planar.Recovery.Letter (Word)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}
    {Δ τ : ℝ} {w : Site → Word A m → ℝ}

open Meet.Mixing.Private (observe array)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Translation.Tilt (Word A m)}
    {B : Reference.Sensor (Field 2) (Word A m)}

def full (T : Translation.Tilt (Word A m)) (τ : ℝ)
    (B : Reference.Sensor (Field 2) (Word A m)) (ω : Field 2) :=
  ∏ i : ↥T.zone, (B.read ω i.val).mean (fun x => (1+T.u i.val x τ).re)

theorem uncut (hb : T.base = B.draw μ) (hp : Translation.Positive T τ) :
    (T.partition τ).re = ∫ ω, full T τ B ω ∂μ.toMeasure := by
  let U := fun i : ↥T.zone => fun x => (1+T.u i.val x τ).re
  let F := fun y : ↥T.zone → Word A m => ∏ i, U i (y i)
  have hw (w) : Translation.weight T τ w = F (T.zone.restrict w) := by
    rw [Translation.weight,hp.product,Complex.ofReal_re,← prod_coe_sort]
    rfl
  have he : T.partition τ = (Reflect.Readout.expect T.base (Translation.weight T τ):ℂ) := by
    simp only [Translation.Tilt.partition,Translation.scan,hp.real,integral_complex_ofReal,
      Reflect.Readout.expect]
  rw [he,Complex.ofReal_re,Joining.expect_word hw,hb,← Meet.Mixing.Private.integral]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact Law.array_factor (fun i : ↥T.zone => B.read ω i.val) U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
