module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Domination.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Change.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Field.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Report.Panel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A forecast made in a free reference box works in a positive field.
The extra cost is the quadratic form of the field removed near the
report. Only the precision and the unperturbed forecast enter otherwise. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination

open MeasureTheory Finset StatisticalMechanics
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Ramp
open Budget.Trial.Relay.Collar (Dominates)
open Budget.Centered (increment logDensity tag_site)
open White (Sample On)
open Equator.Window.Bridge (tags)
open Report (Forecast)
open Sphere.Probe.Box (pair)
open UniqueCFT.Entropy (cmi)

variable {Λ U I J P S : Finset Site} {μ ν : Channel.State} {C X t p q B : ℝ} {Y : Panel}
    {o : ↥Λ} {a b : ↥Λ → ℝ}

private theorem local_increment (hp : P ⊆ U) (hj : J ⊆ U) (hs : S ⊆ U) (hy : Y.support ⊆ U) :
    On U (tags Y) (increment ν X U J P S Y) := by
  intro x y hx hw
  have h (A : Finset Site) (ha : A ⊆ U) :
      logDensity ν X U A (tags Y) x = logDensity ν X U A (tags Y) y :=
    congrArg Real.log (White.density_on ν X A (tag_site hy) x y (fun i hi => hx i (ha hi)) hw)
  simp only [increment,h _ (union_subset (union_subset hj hp) hs),h J hj,
    h _ (union_subset hj hp),h _ (union_subset hj hs)]

theorem transfer (h : Forecast ν X U J P S Y p B t) (hc : 0 ≤ C) (hm : Dominates μ ν U C)
    (hp : P ⊆ U) (hj : J ⊆ U) (hs : S ⊆ U) (hy : Y.support ⊆ U) :
    let F := fun z => max (increment ν X U J P S Y z) 0
    (∫ z, F z ∂White.law μ X) ≤ C * (3/t^2) ∧
      Integrable (fun z => F z ^ p) (White.law μ X) ∧
      (∫ z, F z ^ p ∂White.law μ X) ≤ C * B := by
  intro F
  have he : Measurable (increment ν X U J P S Y) :=
    ((((White.measurable_density ..).log).add (White.measurable_density ..).log).sub
      (White.measurable_density ..).log).sub (White.measurable_density ..).log
  have hf : Measurable F := he.max measurable_const
  have hn (z) : 0 ≤ F z := le_max_right _ _
  have ho : On U (tags Y) F := fun x y hx hw =>
    congrArg (fun z => max z 0) (local_increment hp hj hs hy x y hx hw)
  obtain ⟨_,ha⟩ := record_integral hc hm (tag_site hy) hf ho hn
    ((Change.increment_integrable ν ν X U J P S Y).sup (integrable_const (0:ℝ)))
  obtain ⟨hi,hb⟩ := record_integral hc hm (tag_site hy) (hf.pow_const p)
    (fun x y hx hw => congrArg (· ^ p) (ho x y hx hw)) (fun x => Real.rpow_nonneg (hn x) _) h.finite
  exact ⟨ha.trans (mul_le_mul_of_nonneg_left h.small hc),hi,hb.trans (mul_le_mul_of_nonneg_left h.bound hc)⟩

theorem link (h : Forecast ν X U J P (U \ I) Y p B t)
    (ho : Isolated o a) (hz : b o = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (σ : Channel.Field)
    (hc : 0 ≤ C) (hm : Dominates (graphLaw (ghost betaChi_pos.le o ha) σ) ν U C)
    (hx : Change.Exterior (graphLaw (ghost betaChi_pos.le o ha) σ) ν U I (U \ I) (Λ \ I))
    (hp : P ⊆ I) (hj : J ⊆ I) (hy : Y.support ⊆ I)
    (hpq : p.HolderConjugate q) (ht : 0 < t) (hw : pair 0 b b ≤ 1) :
    cmi (White.H (graphLaw (ghost betaChi_pos.le o (add_nonneg ha hb)) σ) X)
        (truth P) (truth J ∪ Y.read) (truth (Λ \ I)) ≤
      (3*C + C*B + Real.exp ((2*q)^2))/t + pair 0 b b := by
  obtain ⟨ha',hi,hb'⟩ := transfer h hc hm (hp.trans hx.inside) (hj.trans hx.inside)
    sdiff_subset (hy.trans hx.inside)
  have hq := zero_lt_one.trans hpq.symm.lt
  have he := (Tilt.moment ho ha hb σ (mul_nonneg zero_le_two hq.le)).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) hw))
  have h₁ := hx.moment (Tilt.continuous_value o a b) (Tilt.change ho hz ha hb σ) hp hj hy
    (disjoint_sdiff.mono_left hp) hpq ht ha' hi hb' he
  refine h₁.trans (add_le_add ?_ (Tilt.charge ho hz ha hb σ))
  apply le_of_eq
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination
end
