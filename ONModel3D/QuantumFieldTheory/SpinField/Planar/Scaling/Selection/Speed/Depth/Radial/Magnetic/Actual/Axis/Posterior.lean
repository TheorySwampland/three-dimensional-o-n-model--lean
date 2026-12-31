module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.RootChange

/-! Normalize the finite posterior before taking the fixed-law limit.
The transported image density gives the same inverse denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis


open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a : ι → MvPowerSeries κ ℝ}


open Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular operate operate_mul operate_one generator blend blend_embed
  vectorWeight weight_jet jet_action Density weight_box)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk) {x y : Series ι (regular hk)} [Fintype κ]


variable {e} {w : Density ι e} {v : Density κ e}
open LocalTest (finite_step regular_one times times_unit)
open Meet.Restart.Layer (potentialMap)

def entries (w : Density ι e) : Series ι (regular hk) := ofFn w.entry

omit [Fintype ι] in
theorem entries_eq (w : Density ι e) : entries w = w.reading (embed (⟨_,regular_one e⟩ : regular hk)) := by
  apply Series.ext
  intro d
  rw [entries,term_ofFn,Density.reading,operate,lift_embed]
  exact (times_unit e (w.entry d)).symm

omit [Fintype κ] in
theorem pull_read (ha : ∀ i, constantCoeff (a i) = 0)
    (hw : pull a (entries w) = entries v) (x : Series ι (regular hk)) :
    pull a (w.reading x) = v.reading (pull a x) := by
  rw [w.read_blend x,← entries_eq,pull_blend ha,hw,entries_eq,← v.read_blend]

omit [Fintype κ] in
theorem pull_image (hw : pull a (entries w) = entries v) (S : Finset Site) :
    pull a (entries (w.image S)) = entries (v.image S) := by
  change pull a (linear (finite_step e S) (entries w)) =
    linear (finite_step e S) (entries v)
  rw [pull_linear,hw]

theorem cancel_image (P : MvPowerSeries κ (Module.End ℝ E)) (hp : constantCoeff P = 1) :
    Function.Injective (operate P) := by
  intro u v h
  have he := congrArg (operate (invOfUnit P 1)) h
  rwa [← operate_mul,← operate_mul,invOfUnit_mul _ 1 hp,operate_one,operate_one] at he

set_option maxHeartbeats 1200000 in
theorem posterior (ha : ∀ i, constantCoeff (a i) = 0)
    (hw : pull a (entries w) = entries v) (S : Finset Site) (z : Series ι (regular hk)) :
    pull a (operate (w.posterior S) z) = operate (v.posterior S) (pull a z) := by
  apply cancel_image _ (v.image S).operator_zero
  rw [v.normal]
  have hr := pull_read ha hw
  have hs := pull_read ha (pull_image hw S)
  unfold Density.reading at hr hs
  rw [← hs,w.normal,pull_linear,hr]

theorem box (ha : ∀ i, constantCoeff (a i) = 0)
    (e : Estimates hk) (hx : term 0 x = 0) (hy : term 0 (pull a x) = 0) (n : ℕ) :
    pull a (entries (weight_box e x hx n)) = entries (weight_box e (pull a x) hy n) := by
  let L := potentialMap hk n
  have hx' : term 0 (linear L x) = 0 := by rw [term_linear,hx,map_zero]
  have hy' : term 0 (pull a (linear L x)) = 0 := (pull_initial _ _).trans hx'
  have hw := pull_weight e ha hx' hy'
  rw [entries_eq,entries_eq]
  have hi : vectorWeight e (pull a (linear L x)) hy' = weight_box e (pull a x) hy n := by
    clear hw
    revert hy'
    rw [pull_linear]
    exact fun _ => rfl
  rw [hi] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
