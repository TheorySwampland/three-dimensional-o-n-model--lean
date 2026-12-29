module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement
public import UniqueCFT.Entropy.Partition.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! Compare the finite joint state with the actual plane reading.
The mesh refines one ultrafilter of scales. A bad placement may be
chosen separately at each scale, before testing on this same mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter MeasureTheory Set Real StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Partition (sampleInfo)
open Loop.Time
open Loop.Time.Lower.Contact (test)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
    {V : Filter Light.Index} {A B : Set ℂ} {ε : ℝ}

theorem base [V.NeBot] (hV : V ≤ Light.mesh U) {p : ℕ → Prop}
    (h : ∀ᶠ j in V, p j.1) : ∀ᶠ i in U, p i := by
  by_contra hn
  have h' : ∀ᶠ j in Light.mesh U, ¬ p j.1 :=
    Light.eventually_mesh.mpr ((not_eventually.mp hn).eventually.mono
      fun _ hi => .of_forall fun _ => .of_forall fun _ => hi)
  obtain ⟨_,h₁,h₂⟩ := (h.and (h'.filter_mono hV)).exists
  exact h₂ h₁

theorem all_cell {p : ℕ → Circle × ℂ → Prop}
    (h : ∀ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) → ∀ᶠ i in U, p i (ω i)) :
    ∀ᶠ i in U, ∀ w : Circle × ℂ, w.2 ∈ cell → p i w := by
  have hg (i : ℕ) : ∃ w : Circle × ℂ, w.2 ∈ cell ∧ (p i w → ∀ z : Circle × ℂ, z.2 ∈ cell → p i z) := by
    by_cases hh : ∀ z : Circle × ℂ, z.2 ∈ cell → p i z
    · obtain ⟨w,hw⟩ := ae_mem_cell.exists
      exact ⟨w,hw,fun _ => hh⟩
    push Not at hh
    obtain ⟨w,hw,hn⟩ := hh
    exact ⟨w,hw,fun h => (hn h).elim⟩
  choose ω hω hw using hg
  exact (h ω hω).mono hw

theorem close (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (ω : ℕ → Circle × ℂ) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hd : Disjoint A B) (hε : 0 < ε) :
    ∀ᶠ j in Light.mesh U,
      |Light.Patch.cost (test t ω A) (test t ω B) j -
        sampleInfo (entropy ν) (magnify (exp (t j.1)) A) (magnify (exp (t j.1)) B)
          (ω j.1)| < ε := by
  apply Light.eventually_mesh.mpr
  refine .of_forall fun i => ?_
  let a := test t ω A i 0
  let b := test t ω B i 0
  have hh := Plane.box hν
  have hm : Tendsto (fun n => Partition.info (Plane.record n) ∅ a b) atTop
      (𝓝 (cmi (entropy ν) a ∅ b)) :=
    (((hh.read _).add (hh.read _)).sub (hh.read _)).sub (hh.read _)
  have h₀ := exp_pos (t i)
  have hd' : Disjoint a b := sites_disjoint (ha.magnify h₀) (hb.magnify h₀)
    ((disjoint_image_iff (MulAction.injective₀ h₀.ne')).mpr hd) (ω i)
  filter_upwards [Plane.Limit.eventually_layer a,Plane.Limit.eventually_layer b,
    Metric.tendsto_nhds.mp hm _ (half_pos hε)] with n ha hb hn
  have hf := Light.Patch.limit (A := test t ω A) (C := test t ω B) i n hd' ha hb
  filter_upwards [Metric.tendsto_nhds.mp hf _ (half_pos hε)] with k hk
  rw [Real.dist_eq] at hn hk
  exact (abs_sub_le _ (Partition.info (Plane.record n) ∅ a b) _).trans_lt
    ((add_lt_add hk hn).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
