module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition

/-! Measurability of the lattice two-point function with an external
parameter. Each field integral and the two tilted averages use the
original joint spin and position measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut cut_smooth)
open Equator.Quiet.Profile (codim gain)
open Insertion (point_measurable point_bounded codim_hasDerivAt gain_hasDerivAt_exp)

variable {X : Type*} [MeasurableSpace X] {F : Frame} {f L : X → Point 2 → ℝ}
    {Y : X → Observable}

theorem joint_field (F : Frame) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : X × SpinConfiguration 2 => F.field (f p.1) p.2) := by
  let A := (X × SpinConfiguration 2) × Point 2
  have h₁ : Measurable (fun p : A => (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h₂ : Measurable (fun p : A => (p.2, p.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  exact (((hf.comp h₁).mul ((point_measurable F).comp h₂)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem joint_mean (F : Frame) (hf : Measurable (Function.uncurry f))
    (hY : Measurable (Function.uncurry Y)) : Measurable (fun x => F.mean (f x) (Y x)) := by
  have hm := (joint_field F hf).exp
  exact (((hY.mul hm).stronglyMeasurable.integral_prod_right'
    (ν := F.ν.toMeasure)).measurable).div
      (hm.stronglyMeasurable.integral_prod_right' (ν := F.ν.toMeasure)).measurable

theorem joint_source (hν : IsFreeBoundaryState betaChi F.ν)
    (hL : Measurable (Function.uncurry L)) {W : Point 2 → ℝ} (hw : Measurable W) :
    Measurable (fun p : X × Point 2 => F.source W (L p.1) p.2) := by
  have hg : Continuous (fun t : ℝ => gain F.ν F.t (exp t)) :=
    continuous_iff_continuousAt.mpr fun t => (gain_hasDerivAt_exp hν F.t t).continuousAt
  exact (hw.comp measurable_snd).mul (hg.measurable.comp hL)

theorem joint_insert (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : Measurable (Function.uncurry f))
    (hL : Measurable (Function.uncurry L)) (u : ℝ) (z : Site) :
    Measurable (fun p : X × SpinConfiguration 2 => F.insert u z (f p.1) (L p.1) p.2) := by
  have hr : Measurable (Function.uncurry (fun x => F.removed u z (f x))) :=
    hf.mul ((cut_smooth u).continuous.measurable.comp (measurable_snd.sub_const _))
  have hm : Continuous (codim F.ν) :=
    continuous_iff_continuousAt.mpr fun t => (codim_hasDerivAt hν t).continuousAt
  have h₁ := Measurable.of_uncurry_right (f := L) (y := F.position z) hL
  have h₂ := Measurable.of_uncurry_right (f := f) (y := F.position z) hf
  have hc : Measurable (fun x => F.correction u z (L x)) :=
    measurable_const.sub (measurable_const.sub (hm.measurable.comp (h₁.const_add F.t)))
  exact (((hA.translate z).1.comp measurable_snd).mul (joint_field F hr).neg.exp).sub
    (((hc.mul h₂).comp measurable_fst).mul ((point_bounded hρ (F.position z)).1.comp measurable_snd))

theorem joint_pair (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : Measurable (Function.uncurry f))
    (hL : Measurable (Function.uncurry L)) (u v : ℝ) (z : Site) :
    Measurable (fun x => F.pair u v z (f x) (L x)) := by
  let A (x : X) := F.insert u 0 (f x) (L x)
  let B (x : X) := F.insert v z (f x) (L x)
  have ha : Measurable (Function.uncurry A) := joint_insert hν hρ hA hf hL u 0
  have hb : Measurable (Function.uncurry B) := joint_insert hν hρ hA hf hL v z
  exact (joint_mean (Y := fun x => A x * B x) F hf (ha.mul hb)).sub
    ((joint_mean F hf ha).mul (joint_mean F hf hb))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
