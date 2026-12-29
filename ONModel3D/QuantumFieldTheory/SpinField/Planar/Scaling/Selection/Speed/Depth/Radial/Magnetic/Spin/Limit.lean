module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory NonGaussian Stress
open Letter.Packet.Field
open Letter.Packet.Field.Annulus.Symmetry
open Equator.Rigid (normalizedKernel normalizedLaw Growth Measured)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Magnet (projection)
open Thermal.Dose.Leg (odd word_odd)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {x y : space Q Δ}

/-- The measured critical law itself supplies the odd-channel limit,
before the choice of the thermal normalization. -/
theorem measured {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let d := Equator.Law.dimension p Q
    1/2 < d ∧ d < 3/4 ∧ Full (normalizedKernel Q) d := by
  obtain ⟨_,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hu,_⟩ := hg.calibrated hν hS hp hQ (hw.primary hν hS hp hQ).2.1
  obtain ⟨_,_,_,_,hf,_⟩ := Uniqueness.Rank.Radial.Wall.Read.Word.Unit.standard hν hS hp hw h
  exact ⟨by linarith only [hl,hg.gap],by linarith only [hu,hg.gap],hf⟩

local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension (normalizedKernel Q)

private theorem difference (x : space Q Δ) :
    x - action s ho halfTurn x ∈ odd K Δ := by
  let J := action s ho halfTurn
  refine (dense_lift G Δ).induction_on (p := fun y => y - J y ∈ odd K Δ) x
    ((Submodule.isClosed_topologicalClosure _).preimage
      (continuous_id.sub J.continuous)) ?_
  intro a
  rw [← lin_vector,lin_combine,combine,map_sum,← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  unfold J
  rw [action_half]
  rcases Nat.even_or_odd i.val.length with he | hu
  · rw [he.neg_one_pow,one_smul,sub_self]
    exact Submodule.zero_mem _
  · exact Submodule.sub_mem _ (word_odd _ _ hu) (Submodule.smul_mem _ _ (word_odd _ _ hu))

theorem odd_of_half (hx : action s ho halfTurn x = -x) : x ∈ odd K Δ := by
  have h := Submodule.smul_mem _ ((2:ℝ)⁻¹) (difference s ho x)
  rwa [hx,sub_neg_eq_add,← two_smul ℝ x,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h

theorem vanish (hf : Full K Δ) (hd : 0 ≤ Δ)
    (hx : action s ho halfTurn x = -x) (hy : action s ho halfTurn y = -y)
    (he : ∀ i, ⟪x,Stress.Fusion.Odd.Magnet.state K Δ i⟫ =
      ⟪y,Stress.Fusion.Odd.Magnet.state K Δ i⟫) :
    Tendsto (fun t => Stress.Fusion.Odd.Layer.normalized G Δ t (x-y)) (𝓝[>] 0)
      (𝓝 0) := by
  have h := s.geometry.odd_limit hf hd
    (Submodule.sub_mem _ (odd_of_half s ho hx) (odd_of_half s ho hy))
  have hz : projection K Δ (x-y) = 0 := by
    simp only [projection,inner_sub_left,he,sub_self,zero_smul,Finset.sum_const_zero]
  rwa [hz] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
