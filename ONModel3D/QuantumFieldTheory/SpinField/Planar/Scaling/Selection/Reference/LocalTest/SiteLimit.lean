module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Perturbation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Touch

/-! A finite root conditional discards the complementary weights before passage to the full graded core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Reference.Action MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem Strong.hilbert {f : ℕ → regular hk} {g : regular hk} (h : Strong hk f g) :
    Tendsto (fun n => (f n).val) atTop (𝓝 g.val) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hu := h 2 le_rfl
  simp only [Nat.cast_ofNat,Submodule.coe_sub,← MeasureTheory.toReal_eLpNorm] at hu
  simpa only [dist_eq_norm,MeasureTheory.Lp.norm_def] using hu

variable {ι : Type} {m : ℕ} {B : Channel (width m) A} {hB : B.push q = q}
    (e : Estimates hB) (h : Action.Series ι (regular hB)) (h0 : Series.term 0 h = 0)
    (hh : Homogeneous q)

def weight_root (hh : Homogeneous q) (i : Site) : Density ι e :=
  boltzmann e (fun d => Meet.Restart.Layer.touch hB hh i (Series.term d h))
    (by rw [h0,Meet.Restart.Layer.touch_zero])

theorem entry_limit (i : Site) (d : ι →₀ ℕ) :
    Strong hB (fun n => (weight_site e h h0 n i).entry d) ((weight_root e h h0 hh i).entry d) :=
  boltzmann_limit e _ _ _ _ (fun a => Meet.Restart.Layer.split_tendsto hB hh i (Series.term a h)) d

theorem root_limit (i : Site) (d : ι →₀ ℕ) (f : regular hB) :
    Strong hB (fun n => (weight_site e h h0 n i).gamma i d f)
      ((weight_root e h h0 hh i).gamma i d f) :=
  Density.gamma_limit (entry_limit e h h0 hh i) i f d

variable [Fintype ι] [DecidableEq ι]

theorem finite_deletion (n : ℕ) (i : Site) (z : Action.Series ι (regular hB)) :
    Series.lift ((weight_box e h h0 n).gamma i) z = Series.lift ((weight_site e h h0 n i).gamma i) z :=
  Density.canonical (excludes_complement e h h0 n i) (box_factor e h h0 n i) z

theorem letter_limit (i : Site) (d : ι →₀ ℕ) (f : regular hB) :
    Tendsto (fun n => ((weight_box e h h0 n).gamma i d f).val) atTop
      (𝓝 ((weight_root e h h0 hh i).gamma i d f).val) := by
  refine (root_limit e h h0 hh i d f).hilbert.congr fun n => ?_
  have he := congrArg (Series.term d) (finite_deletion e h h0 n i (Series.embed f))
  rw [Series.lift_embed,Series.lift_embed] at he
  exact congrArg Subtype.val he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
