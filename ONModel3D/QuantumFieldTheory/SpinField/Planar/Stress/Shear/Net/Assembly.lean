module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Translation

/-! Positivity from the physical Gaussian network. The two limits are
ordered. At a fixed report spacing one takes a lattice subsequence
converting the magnetic units. Only after this is the report spacing
sent to zero. No stress field or stress Ward law is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Passage

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open Response (mesh velocity)
open Response.Cell (product)
open Response.Smoothing (pair_zero pair_continuous read read_moment read_continuous)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c : ℝ} {m : ℕ → ℕ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {B C M A : ℝ} {X Y : Observable} {u : Response.Test}

open Law.Limit (discrete ordinary spacing reciprocal Pairing)
open Law.Sensor (table intensity measurement)
open Response.Root (entry weights)
variable {ℓ : ℝ} {a b : Spacing} {v : Site}

open Law.Limit (window)
open Scaling.Collision (HasProducts)

theorem principal_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : Pairing ν z μ Δ c m) (hs : StrictMono m)
    (hk : 1 ≤ (k:ℝ)) (hk' : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (hr : Response.Coarse.Bound ν z μ (Grid.Net.reading W ν H k) A)
    (hm : HasProducts μ) (u : Response.Test) :
    Tendsto ((program hA u).principal (window W c) H k hk Δ hm u.stream (cutoff A))
      (𝓝[>] 0) (𝓝 (Response.magneticReading μ u)) := by
  obtain ⟨C,ε,_,hε,he⟩ := hr u
  have ht : Tendsto (fun t => (pitch t).val) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    pitch_tendsto.mono_right nhdsWithin_le_nhds
  have hx := (ht.rpow_const (Or.inr hε.le)).const_mul C
  rw [Real.zero_rpow hε.ne', mul_zero] at hx
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [pitch_tendsto.eventually he, hx.eventually_lt_const hδ] with t ht' hδ'
  have hi : StrictMono (fun j => steps t * m j) :=
    fun _ _ hij => Nat.mul_lt_mul_of_pos_left (hs hij) (steps_pos t)
  have hl := response_limit hν hS h hp hs W H hk hk' (steps_pos t) (cutoff_one hA t) hm u
  rw [Real.dist_eq]
  exact (le_of_tendsto (hl.sub_const (Response.magneticReading μ u)).abs (hi.tendsto_atTop.eventually ht')).trans_lt hδ'

theorem physical_detector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : Pairing ν z μ Δ c m) (hs : StrictMono m)
    (hk' : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (hr : Response.Coarse.Bound ν z μ (Grid.Net.reading W ν H k) A)
    (hc : Law.Gain.UniformDecay (window W c) H k hk Δ μ)
    (hm : HasProducts μ) (u : Response.Test) :
    Nonempty (Detector hm (Response.magneticReading μ u)) :=
  (program hA u).principal_detector hν hS h u.compact_stream hc (program_end hA u)
    (principal_tendsto hν hS h hp hs hk hk' hA hr hm u)

theorem shear_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : Pairing ν z μ Δ c m) (hs : StrictMono m)
    (hk' : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (hr : Response.Coarse.Bound ν z μ (Grid.Net.reading W ν H k) A)
    (hc : Law.Gain.UniformDecay (window W c) H k hk Δ μ) :
    0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
  obtain ⟨u,_,hu⟩ := Response.magnetic_detector h.normalized (one_half_pos.trans h.lower)
  obtain ⟨T⟩ := physical_detector hν hS h hp hs hk' hA hr hc (Law.regular hν hS h).products u
  exact T.shear_positive hν hS h hu.ne'

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
