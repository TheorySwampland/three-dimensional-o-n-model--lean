module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Return from the joint reading to the original covariance with the exact scene amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

open Stress.Fixed.Construction.Displacement (shift_mean)
open QFTInfra.LatticeMaximalCorrelation (shift_zero shift_shift)

theorem transfer (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hb : scalePrice F.ν B)
    (hu : Units t σ 0 0 K) (ht : 0 ≤ t) (hl : 0 < L) (ha : 0 < a)
    {x y : Point 2} {z : Site} :
    let f := field F L t σ y
    let c := y - F.position z
    let g := field F L t σ c
    cov F f (F.insert u 0 f (length t σ y)) (F.point x) =
      a * cov F g (F.point (x+F.position z)) (Cloud.leg F a u z g (length t σ c)) := by
  intro f c g
  have hc (q : Point 2) : q+F.position z+c = q+y := by unfold c; abel
  have hg (q : Point 2) : g (q+F.position z) = f q := by
    unfold g f
    rw [field_eq,field_eq,hc]
  have hw : length t σ c (F.position z) = length t σ y 0 := by
    rw [length_eq,length_eq,← zero_add (F.position z),hc]
  have hf := (positive hν hb hu ht hl y).toCompactSource
  rw [Source.Insertion.cov_comm F g,Cloud.leg,Cloud.cov_smul,← mul_assoc,mul_inv_cancel₀ ha.ne',
    one_mul,translate_insert hg hw,Frame.point_shift]
  exact (translate_cov hν hg (Frame.covered_weight hρ hf)
    (Frame.insert_bounded hρ hA hf u 0 _) (Source.Insertion.point_bounded hρ x)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
