module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample

/-! On a fixed row finite readings have the expected limiting pairings.
A reading that avoids a set of sites factors through all digits outside that set. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict

open Filter MeasureTheory StatisticalMechanics
open Scaling.Equator
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Scaling.Selection.Network.Eliminate.Origin.Outside (record_integral)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Entropy (sum_weight_mul_restrict)
open NonGaussian (betaChi)
open scoped Topology

local notation "Bits" => UniqueCFT.Entropy.Pattern
local notation "Ω" => SpinConfiguration 2
local notation "massOf" => UniqueCFT.Entropy.weight

private theorem table_limit {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (i : ℕ) (b c : Reading) (F : ℝ → ℝ → ℝ) :
    Tendsto (fun nk : ℕ × ℕ => let p : Light.Index := (i,nk)
      ∑ w : Law.Words p, Law.mass p w * F (b.wave p w) (c.wave p w))
      (atTop.curry atTop) (𝓝 (∫ σ, F (b.value σ) (c.value σ) ∂ν.toMeasure)) := by
  let D := b.s ∪ c.s
  let f (w : Bits D) := F (b.f (restrictBits Finset.subset_union_left w))
    (c.f (restrictBits Finset.subset_union_right w))
  have hm : MeasurePreserving Plane.word ν.toMeasure (Plane.data ν).toMeasure :=
    ⟨Plane.measurable_word, by rw [Plane.data,ProbabilityMeasure.toMeasure_map]⟩
  have href : (∑ w : Bits D, massOf (Plane.data ν) w * f w) =
      ∫ σ, F (b.value σ) (c.value σ) ∂ν.toMeasure := by
    rw [record_integral (Plane.data ν) hm D f]
    rfl
  have hsub (w : Bits D) : Tendsto (fun n => massOf (Plane.data (Plane.sample n)) w)
      atTop (𝓝 (massOf (Plane.data ν) w)) := by
    simpa only [Set.inter_self,UniqueCFT.Entropy.weight] using Plane.Bridge.weight_limit hν w w
  have hfin : Tendsto (fun n => ∑ w : Bits D, massOf (Plane.data (Plane.sample n)) w * f w)
      atTop (𝓝 (∑ w : Bits D, massOf (Plane.data ν) w * f w)) :=
    tendsto_finsetSum _ fun w _ => (hsub w).mul_const (f w)
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop.curry atTop) atTop :=
    tendsto_fst.mono_left curry_le_prod
  rw [← href]
  apply (hfin.comp hfst).congr'
  obtain ⟨m,hm⟩ := (tendsto_atTop.mp Light.Plane.shell_exhaust D).exists
  apply eventually_curry_iff.mpr
  filter_upwards [Plane.Limit.eventually_layer (Plane.layer m)] with n hn
  filter_upwards [eventually_ge_atTop m] with k hk
  let p : Light.Index := (i,n,k)
  have hD : D ⊆ Light.Patch.total p := hm.trans (Plane.block_mono hk hn)
  have hb : b.s ⊆ Light.Patch.total p := Finset.subset_union_left.trans hD
  have hc : c.s ⊆ Light.Patch.total p := Finset.subset_union_right.trans hD
  change (∑ w : Bits D, massOf (Plane.data (Plane.sample n)) w * f w) =
    ∑ w : Law.Words p, Law.mass p w * F (b.wave p w) (c.wave p w)
  rw [← sum_weight_mul_restrict (Plane.data (Plane.sample n)) hD f]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Reading.wave,dite_eq_left hb,Reading.wave,dite_eq_left hc]
  rfl

theorem table_sq_limit {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (i : ℕ) (b c : Reading) :
    Tendsto (fun nk : ℕ × ℕ => let p : Light.Index := (i,nk)
      ∑ w : Law.Words p, Law.mass p w * (b.wave p w - c.wave p w)^2)
      (atTop.curry atTop) (𝓝 (‖b.lattice ν - c.lattice ν‖^2)) := by
  rw [b.norm_sub_lattice_sq ν c]
  exact table_limit hν i b c fun x y => (x-y)^2

theorem table_mul_limit {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (i : ℕ) (b c : Reading) :
    Tendsto (fun nk : ℕ × ℕ => let p : Light.Index := (i,nk)
      ∑ w : Law.Words p, Law.mass p w * (b.wave p w * c.wave p w))
      (atTop.curry atTop) (𝓝 (∫ σ, b.value σ * c.value σ ∂ν.toMeasure)) :=
  table_limit hν i b c (· * ·)

theorem wave_rest (b : Reading) (Y : Finset UniqueCFT.Entropy.Sweep.Site) (hb : ∀ j ∈ b.s, j.1 ∉ Y)
    (p : Light.Index) {s : Finset Plane.Bit} (hs : s ⊆ Plane.block p.2.2 Y) :
    ∃ f : Bits (Light.Patch.total p \ s) → ℝ, b.wave p = f ∘ rest s := by
  by_cases h : b.s ⊆ Light.Patch.total p
  · have h' : b.s ⊆ Light.Patch.total p \ s := by
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨h hj,fun hjs => hb j hj (Plane.mem_block.mp (hs hjs)).1⟩
    refine ⟨b.f ∘ restrictBits h',?_⟩
    funext w
    rw [Reading.wave,dite_eq_left h]
    rfl
  · exact ⟨fun _ => 0, by funext w; rw [Reading.wave,dite_eq_right h]; rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict
end
