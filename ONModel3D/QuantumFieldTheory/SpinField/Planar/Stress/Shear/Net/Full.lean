module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Full.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Full.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Smoothing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Nonzero.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit

/-! The complete Taylor response detects a positive magnetic shear
square. The quadratic and higher terms are controlled inside the
radial experiment. No decay bound on lattice stress insertions,
wall comparison or single-box displacement estimate enters here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Full

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open Response (mesh velocity)
open Response.Root (Weight)
open Response.Flux
open Law.Limit (spacing window)
open Law.Sensor (table intensity measurement)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c : ℝ} {m : ℕ → ℕ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {B C M A h L : ℝ} {u : Response.Test} {a : Spacing} {n d : ℕ}

open Response.Local (Region)
open Response.Root (CoarseTail total)
open Response.Coarse (Error)
open Response (magneticReading)
open Passage (steps steps_pos pitch pitch_tendsto cutoff cutoff_one)
open Law.Limit (WeightedPairing)
open Scaling.Collision (HasProducts)

theorem total_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (hA : 1 < A)
    (ht : CoarseTail ν z W H k A) (u : Response.Test) :
    ∃ R : Region u, Error (fun h n =>
      total R ν z W H k A h n - magneticReading μ u) := by
  obtain ⟨R,c,C,q,hc,hC,he⟩ := ht u
  have ha : Error (fun t n =>
      Response.Smoothing.translation ν z (mesh n) u t - total R ν z W H k A t n) := by
    refine ⟨C, 1, hC, zero_lt_one, ?_⟩
    filter_upwards [he, Response.Coarse.tail hA hc q] with t h₀ h₁
    filter_upwards [h₀] with n hn
    rw [Real.rpow_one]
    exact hn.trans (mul_le_mul_of_nonneg_left h₁ hC.le)
  have hv := Response.Coarse.variation_error hν hS h.convergence u
  have hd := R.margin.tendsto_translation hS h.convergence
    (spinKernelLimit_of_conformal hν hS h 2)
  exact ⟨R, (ha.neg.add (hv.add (Error.of_tendsto hd))).congr fun _ _ => by ring⟩

theorem all_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : WeightedPairing ν z μ Δ c m) (hs : StrictMono m)
    (hk : 1 ≤ (k:ℝ)) (hk' : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (R : Region u) (he : Error (fun t n =>
      total R ν z W H k A t n - magneticReading μ u)) (hm : HasProducts μ) :
    Tendsto ((program hA R).allReadings (window W c) H k hk Δ hm u.stream (cutoff A))
      (𝓝[>] 0) (𝓝 (magneticReading μ u)) := by
  obtain ⟨C,ε,_,hε,herr⟩ := he
  have ht : Tendsto (fun t => (pitch t).val) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    pitch_tendsto.mono_right nhdsWithin_le_nhds
  have hx := (ht.rpow_const (Or.inr hε.le)).const_mul C
  rw [Real.zero_rpow hε.ne', mul_zero] at hx
  have hw := (Response.Coarse.width_tends A).const_mul 2
  rw [mul_zero] at hw
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [pitch_tendsto.eventually herr, hx.eventually_lt_const hδ,
    pitch_tendsto.eventually (fits R),
    pitch_tendsto.eventually (hw.eventually_le_const R.pos)] with t ht' hδ' hr hf
  have hi : StrictMono (fun j => steps t * m j) :=
    fun _ _ hij => Nat.mul_lt_mul_of_pos_left (hs hij) (steps_pos t)
  have hl := total_tendsto hν hS h hp hs W H hk hk' (steps_pos t) (cutoff_one hA t) R hf hr hm
  rw [Real.dist_eq]
  exact (le_of_tendsto (hl.sub_const (magneticReading μ u)).abs
    (hi.tendsto_atTop.eventually ht')).trans_lt hδ'

theorem detector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : WeightedPairing ν z μ Δ c m) (hs : StrictMono m)
    (hk' : 4 ≤ (k:ℝ)) (hA : 1 < A) (ht : CoarseTail ν z W H k A)
    (hc : Law.Gain.UniformDecay (window W c) H k hk Δ μ)
    (hm : HasProducts μ) (u : Response.Test) :
    Nonempty (Detector hm (magneticReading μ u)) := by
  obtain ⟨R,he⟩ := total_error hν hS h hA ht u
  have ha : 0 ≤ A := zero_le_one.trans hA.le
  exact (program ha R).all_detector hν hS h u.compact_stream hc (program_end ha R)
    (all_tendsto hν hS h hp hs hk hk' ha R he hm)

theorem shear_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : WeightedPairing ν z μ Δ c m) (hs : StrictMono m)
    (hk' : 4 ≤ (k:ℝ)) (hA : 1 < A) (ht : CoarseTail ν z W H k A)
    (hc : Law.Gain.UniformDecay (window W c) H k hk Δ μ) :
    0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
  obtain ⟨u,_,hu⟩ := Response.magnetic_detector h.normalized (one_half_pos.trans h.lower)
  obtain ⟨T⟩ := detector hν hS h hp hs hk' hA ht hc (Law.regular hν hS h).products u
  exact T.shear_positive hν hS h hu.ne'

end Full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
