module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Compare.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use each physical estimate where it is uniform. The initial
probe size and the initial chord threshold shrink together only
after the two auxiliary scales have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare

open Real Filter Set Metric
open Critical NonGaussian Stress.Fixed
open Final (Scene Rates series)
open Peak Peak.Curvature
open scoped Topology

open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (probe Window)
open Sampled (Visit)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {O V : Set (FieldLaw 2)} {r : Rates} {K : ℝ}

variable {ho : IsOpen V} {hv : s.F ⊆ V} {z : ℕ → Sample} {u : Ultrafilter ℕ}
    {E : (s.narrow V ho hv).Correction} {y : ℕ → ℝ × ℝ}

variable (v : Visit (s.narrow V ho hv) E z u) (hO : V ⊆ O)
    (hy : ∀ᶠ i in u, (y i).1 ∈ Icc (0:ℝ) 1 ∧ (y i).2 ∈ Icc K⁻¹ K)
include v hO hy
theorem angular (h : Wide s O r K) :
    Angular u (path s r z y) (fun i => r.b_x * stage s z i)
      (fun i => exp (-(r.b_h*stage s z i))) := by
  intro η hη
  filter_upwards [h _ hη] with n hn
  filter_upwards [hn.visit hO v hy] with i hi
  exact fun _ hε => normalize hη (hi _ hε)

theorem narrow (hr : 0 < r.b_h) (h : CompactSensor s O r K) :
    Narrow u (path s r z y) (fun i => exp (-(r.b_h*stage s z i))) := by
  filter_upwards [h] with n hn
  intro η hη
  filter_upwards [hn η hη,self_mem_nhdsWithin] with a ha ha'
  filter_upwards [ha.visit hO v hy,(shrinking hr v).eventually (gt_mem_nhds ha')] with i hi hb
  exact fun _ hε => normalize hη (hi _ hε _ ⟨exp_pos _,hb.le⟩)

theorem chord (h : CompactGate s O r K) :
    Chord u (path s r z y) (fun i => exp (-stage s z i)) := by
  have hl : Tendsto (fun i => exp (-stage s z i)) u (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (time v))
  filter_upwards [h] with n hn
  filter_upwards [hn] with a ha
  intro η hη
  filter_upwards [ha η hη,self_mem_nhdsWithin] with ε hε hε'
  filter_upwards [hε.visit hO v hy,hl.eventually (gt_mem_nhds hε')] with i hi hb
  exact normalize hη (hi _ ⟨exp_pos _,hb.le⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare
end
