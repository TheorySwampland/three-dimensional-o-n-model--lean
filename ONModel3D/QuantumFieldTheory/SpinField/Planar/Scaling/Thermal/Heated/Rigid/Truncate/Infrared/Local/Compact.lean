module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Local.Window

/-! Compactness of normalized pairs after fixing a common window away from the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}


theorem localize_limit {δ : ℝ} (hδ : 0 < δ) {p q : ℕ → Site}
    (hp : ∀ᶠ i in atTop, p i ∈ box (12*m.u i) ∧ q i ∈ box (12*m.u i) ∧
      δ * m.u i ≤ ‖p i-q i‖) :
    ∃ (v w : Point 2) (k : ℕ → ℕ), StrictMono k ∧ Good (![v,w] : Config 2 2) ∧
      Tendsto (fun i => m.wide.atSite (k i) ∘ ![p (k i)-m.offset (k i),q (k i)-m.offset (k i)])
        atTop (𝓝 ![v,w]) := by
  let X := fun i => (m.localize i (p i),m.localize i (q i))
  let D := Metric.closedBall (0 : Point 2) (7/16)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hh : ∀ᶠ i in atTop, X i ∈ D ×ˢ D := by
    filter_upwards [hp] with i hi
    refine ⟨?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact (m.localize_range i hi.1).2
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (m.localize_range i hi.2.1).2
  obtain ⟨z,hz,k,hk,ht⟩ := (hD.prod hD).tendsto_subseq' hh.frequently
  refine ⟨z.1,z.2,k,hk,?_,?_⟩
  · have h₁ : 1/16 ≤ ‖z.1‖ := ge_of_tendsto ht.fst_nhds.norm
      ((hk.tendsto_atTop.eventually hp).mono fun _ hi => (m.localize_range _ hi.1).1)
    have h₂ : 1/16 ≤ ‖z.2‖ := ge_of_tendsto ht.snd_nhds.norm
      ((hk.tendsto_atTop.eventually hp).mono fun _ hi => (m.localize_range _ hi.2.1).1)
    have h₃ : δ/64 ≤ ‖z.1-z.2‖ := ge_of_tendsto (ht.fst_nhds.sub ht.snd_nhds).norm
      ((hk.tendsto_atTop.eventually hp).mono fun _ hi => m.localize_gap _ hi.2.2)
    have hne : z.1 ≠ z.2 := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h₃))
    have hr (x) (h : x ∈ D) : radius x < 1 := by
      rw [Metric.mem_closedBall,dist_zero_right] at h
      exact (Collision.Ring.radius_le_two_norm x).trans_lt (by linarith only [h])
    refine ⟨?_,?_,?_⟩
    · intro i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne e).elim
      · exact (hne e.symm).elim
      · rfl
    · intro i
      fin_cases i
      · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h₁)
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h₂)
    intro i
    fin_cases i
    · exact hr _ hz.1
    exact hr _ hz.2
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact ht.fst_nhds
  exact ht.snd_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
