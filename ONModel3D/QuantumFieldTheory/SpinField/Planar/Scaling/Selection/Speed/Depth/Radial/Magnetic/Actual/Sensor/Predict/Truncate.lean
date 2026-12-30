module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Space
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Telescope
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Canonical projections approximate the whole potential in the
moving law. Test a translated projection and then exhaust the sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project cubes)
open Meet.Reading.Orbit (step source)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows follows_expand)
open Chain.Scale.Report.Gain
open scoped Classical Topology
open NonGaussian Real
open Meet.Restart.Layer (translate)
open Chain.Scale.Report.Gain.Interior (Interval pairing shell outside)
open Chain.Scale.Report.Gain.Carrier (canon Decays layer_size)
open Chain.Scale.Report.Gain.Carrier.Feedback (cutoff layer_norm)
open StatisticalMechanics (moveIndex)
open scoped RealInnerProductSpace
open Chain.Scale.Report.Gain.Carrier.Contact (summed_canon)
open Chain.Scale.Report.Gain.Carrier.Feedback (cutoff_error)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {σ : Type*} {l : Filter σ} {P : σ → Letters A} {p : Letters A}
    {d D : ℝ} {k : ℕ} {R : σ → ℕ}
    (hP : ∀ t S x, 0 < entries (P t) S x)
    {V : ∀ t, Hilbert (P t)} {W : Hilbert p}

theorem follows_cutoff (hd : 0 < d) (hk : 1 ≤ k) (hR : Tendsto R l atTop)
    (hb : ∀ᶠ t in l, Decays (P t) (2*k) d D (canon (hP t) (V t)))
    (hv : Follows l P p V W) :
    Follows l P p (fun t => cutoff (P t) (canon (hP t) (V t)) (R t)) W := by
  have ht : Tendsto (fun t => D * exp (-(d * (R t/16+1:ℕ)))) l (𝓝 0) := by
    have hr := (tendsto_add_atTop_nat 1).comp ((Nat.tendsto_div_const_atTop
      (by decide : 16 ≠ 0)).comp hR)
    have hs := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-d)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))).comp hr).const_mul D
    rw [mul_zero] at hs
    refine hs.congr fun t => ?_
    simp only [Function.comp_apply,← Real.exp_natCast_mul,mul_neg,mul_comm]
  refine Follows.of_close fun ε hε => ⟨V,W,hv,?_,by rw [sub_self,norm_zero]; exact hε.le⟩
  filter_upwards [hb,ht.eventually_le_const hε] with t h₁ h₂
  have he := cutoff_error hd hk h₁ (R t)
  rw [summed_canon (hP t) hk hd h₁,norm_sub_rev] at he
  exact he.trans h₂

def term (hh : Homogeneous p) (n : ℕ) (Z : Hilbert p) (w : ∀ r, Word A r → ℝ) (u : Site) :=
  if u ∈ box (3*n/4) then ⟪Z,translate hh u (cutoff p w n)⟫ else 0

theorem energy_sum (hh : Homogeneous p) (n : ℕ) (Z : Hilbert p) (w : ∀ r, Word A r → ℝ) :
    ⟪Z,(Hilbert.tests p).expand (box n) (Carrier.energy w n)⟫ = ∑' u, term hh n Z w u := by
  unfold term
  rw [Carrier.Feedback.expand_cutoff hh,inner_sum,
    tsum_eq_sum (s := box (3*n/4)) fun _ h => ite_eq_right h]
  exact sum_congr rfl fun _ hu => (ite_eq_left hu).symm

theorem term_limit (hh : ∀ t, Homogeneous (P t)) (hp : Homogeneous p)
    (hd : 0 < d) (hk : 1 ≤ k) (hR : Tendsto R l atTop) (hw : Words l P p)
    (hb : ∀ᶠ t in l, Decays (P t) (2*k) d D (canon (hP t) (V t)))
    (hv : Follows l P p V W)
    {Y : ∀ t, Hilbert (P t)} {Z : Hilbert p} (hy : Follows l P p Y Z) (u : Site) :
    Tendsto (fun t => term (hh t) (R t) (Y t) (canon (hP t) (V t)) u) l
      (𝓝 ⟪Z,translate hp u W⟫) := by
  refine (hy.inner hw ((follows_cutoff hP hd hk hR hb hv).translate hh hp u)).congr' ?_
  obtain ⟨n,hn⟩ := (StatisticalMechanics.eventually_subset_box ({u} : Finset Site)).exists
  filter_upwards [hR.eventually_ge_atTop (4*n)] with t ht
  exact (ite_eq_left (Critical.Cut.box_subset (show n ≤ 3*R t/4 by omega)
    (hn (mem_singleton_self _)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end
