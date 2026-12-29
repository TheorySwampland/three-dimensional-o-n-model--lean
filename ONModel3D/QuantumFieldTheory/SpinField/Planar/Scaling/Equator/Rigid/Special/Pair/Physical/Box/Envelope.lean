module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The lattice bound by an inverse square provides one integrable function on a fixed enlarged box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box

open Critical Filter NonGaussian Collision MeasureTheory
open QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ → ℕ} {ε : ℝ}


open Harmonic.Volume (major integrable_major off)

private theorem probe_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x : Point 2, x ≠ 0 →
      |grid ν (probeUnit ν S p) (mesh (n i)) x 0| ≤ C * major 1 x := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  let m := fun i => max (n i) 1
  have hm (i) : 0 < m i := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono (fun _ => le_max_left _ _) hn
  have he : ∀ᶠ i in atTop, mesh (n i) = reciprocal (m i) (hm i) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    apply Subtype.ext
    simp only [mesh_val hi,reciprocal,m,max_eq_left hi]
  have hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (m i) (hm i)))
      atTop (𝓝 Q) := hl.congr' (he.mono fun _ hi => congrArg (law ν S (probeUnit ν S p)) hi)
  obtain ⟨C,hC,hb⟩ := hg.grid hν hS hp hm ht hl'
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,he] with i hi he' x hx
  rw [he']
  simpa only [sub_zero,major,Real.rpow_neg (norm_nonneg _),Real.rpow_two,one_div] using hi x 0 hx

theorem dominated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hε : 0 < ε) :
    ∃ B : Point 2 → ℝ, Integrable B ∧ ∀ᶠ i in atTop,
      ∀ᵐ x, ‖charge ν (probeUnit ν S p) ε (n i) x‖ ≤ B x := by
  obtain ⟨C,hC,hb⟩ := probe_bound hν hS hp hn hl
  let U := Metric.ball (0 : Point 2) (2*ε+2)
  refine ⟨U.indicator (fun x => C * major 1 x),
    (integrable_indicator_iff measurableSet_ball).mpr ((integrable_major 1 _).const_mul C),?_⟩
  filter_upwards [hb,charge_support hn hε ν (probeUnit ν S p)] with i hi hs
  filter_upwards [off] with x hx
  by_cases h : x ∈ U
  · rw [Set.indicator_of_mem h,Real.norm_eq_abs,charge,clipped]
    split
    · exact hi x hx
    rw [abs_zero]
    unfold major
    positivity
  rw [Set.indicator_of_notMem h,hs x h,norm_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box
end
