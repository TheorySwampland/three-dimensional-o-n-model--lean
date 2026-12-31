module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rim.Halo
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uniform trace response along any confined variation
is bounded by the mean of the circular majorant. This estimate
holds throughout the enlarged interval used for interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux

open Critical Critical.Interaction Filter MeasureTheory Set Real NonGaussian
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Level.Near.Ward (atField Positive Invariant)
open Level.Near.Rim (Located halo)
open Polar (doubled doubled_ae doubled_smul)
open Sphere (half whole)
open scoped Topology

variable {P Q : FieldLaw 2} {c Δ s a A r T t C : ℝ} {U V W Z : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

theorem double_add (U V : Lp ℝ 2 Q.toMeasure) :
    doubled hz (U+V) = doubled hz U + doubled hz V := by
  rw [doubled,doubled,doubled,
    show Lp.compMeasurePreserving _ hz (U+V) =
      Lp.compMeasurePreserving _ hz U + Lp.compMeasurePreserving _ hz V from
        map_add (Lp.compMeasurePreservingₗᵢ ℝ _ hz) U V]
  abel

theorem double_sub (U V : Lp ℝ 2 Q.toMeasure) :
    doubled hz (U-V) = doubled hz U - doubled hz V := by
  rw [doubled,doubled,doubled,
    show Lp.compMeasurePreserving _ hz (U-V) =
      Lp.compMeasurePreserving _ hz U - Lp.compMeasurePreserving _ hz V from
        map_sub (Lp.compMeasurePreservingₗᵢ ℝ _ hz) U V]
  abel

theorem whole_form (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (T : ℝ) :
    ⇑(doubled hz (T • half hu)) =ᵐ[Q.toMeasure] fun w => T * whole hu w := by
  rw [doubled_smul]
  exact (Lp.coeFn_smul T _).trans ((doubled_ae hz (half hu)).fun_comp (T * ·))

theorem whole_invariant (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hd : Δ ∈ Ioo (0:ℝ) (3/2))
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) (T : ℝ) :
    Invariant hz ht (doubled hz (T • half hu)) := by
  refine Invariant.double (fun θ => Lp.ext ?_)
  have he := whole_form hz hu T
  exact (Lp.coeFn_compMeasurePreserving _ (ht θ)).trans
    (((ht θ).quasiMeasurePreserving.ae_eq_comp he).trans
      (((Polar.whole_tilt hu hz hd (ht θ)).fun_comp (T * ·)).trans he.symm))

theorem bracket (hd : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (hs : 0 < s) (ht : 0 ≤ t) (hfit : t*A ≤ T)
    (hy : DensityReads hu (future.indicator fun x => Sphere.weight (3-Δ) x * halo s x) V)
    (h : Located hu A s U) :
    let X := doubled hz (T • half hu)
    let Y := doubled hz V
    let D := t • doubled hz U
    Positive hu (X-(t*A) • Y) ∧ Positive hu ((X+D)-(X-(t*A) • Y)) ∧
      Positive hu (X+(t*A) • Y-(X+D)) := by
  intro X Y D
  obtain ⟨F,G,W,Z,hF,hG,_,_,hf,hg,hw,hz',he⟩ := h
  have h₁ := (hf.dominated hs hA hd hF hw hy).add (Positive.upper hd hG hz')
  have h₂ := (hg.dominated hs hA hd hG hz' hy).add (Positive.upper hd hF hw)
  have h₃ : Positive hu (A • V-U) := by rw [he]; convert h₁ using 1; abel
  have h₄ : Positive hu (A • V+U) := by rw [he]; convert h₂ using 1; abel
  have hp := mul_nonneg ht hA
  have hT := hp.trans hfit
  have hh := (Rim.round s).upper (3-Δ)
  have h₀ : Positive hu (T • half hu - (t*A) • V) := by
    refine Rim.positive_sub hd (Upper.spherical _ hT) (hh.smul hp)
      (spherical_reads hu hd hT) (hy.smul hd hh hp) ?_
    intro x _
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Sphere.weight_pos _ _).le ((Rim.round s).le x)) hp).trans
      (mul_le_mul_of_nonneg_right hfit (Sphere.weight_pos _ _).le)
  refine ⟨?_,?_,?_⟩
  · simpa only [X,Y,double_sub,doubled_smul] using h₀.double hz
  · have hh' := (h₄.double hz).smul ht
    rw [double_add,doubled_smul,smul_add,smul_smul] at hh'
    unfold Y D
    convert hh' using 1
    abel
  · have hh' := (h₃.double hz).smul ht
    rw [double_sub,doubled_smul,smul_sub,smul_smul] at hh'
    unfold Y D
    convert hh' using 1
    abel

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "g₀" => doubled hz (T • half (And.left (And.right (Sphere.calibrate hν hS hp hQ hd))))

theorem along (hP : P.toMeasure = Q.toMeasure.tilted g₀)
    (hZ : Positive u₀ Z) (htrace : Dyson.sweep (tilt_preserving hν hS hp hQ) Z = T • half u₀)
    (hy : DensityReads u₀ (future.indicator fun x => Sphere.weight (3-Δ) x * halo s x) V)
    (hmean : atField ((2:ℝ) • g₀) (doubled hz V) ≤ C) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hs : 0 < s) (hfit : r*A ≤ T)
    (h : Located u₀ A s U) (ht : t ∈ Icc 0 r) :
    |Interpolate.response P.toMeasure (shift P (doubled hz U)) (shift P Z) t| ≤ r*A*C := by
  have hh := Sphere.calibrate hν hS hp hQ hd
  have h₀ := (mul_le_mul_of_nonneg_right ht.2 hA).trans hfit
  have hT := (mul_nonneg ht.1 hA).trans h₀
  have hX := (Positive.upper hh.1 (Upper.spherical _ hT) (spherical_reads u₀ hh.1 hT)).double hz
  have hY := (Positive.upper hh.1 ((Rim.round s).upper _) hy).double hz
  obtain ⟨hm,hl,hv⟩ := bracket hz hh.1 hA hs ht.1 h₀ hy h
  have hc := hm.add hl
  rw [add_sub_cancel] at hc
  rw [response hh.2.2 hP hX hc]
  have hi := whole_invariant hz u₀ hh.1 (tilt_preserving hν hS hp hQ) T
  have hj : Invariant hz (tilt_preserving hν hS hp hQ) (doubled hz V) :=
    Invariant.double fun θ => (Rim.round s).fixed hz hh.1 hy (tilt_preserving hν hS hp hQ θ)
  have hb := Ward.angular hν hS hp hQ hd (mul_nonneg ht.1 hA) hX hY hZ hm hl hv hi hj
    (congrArg (doubled hz) htrace)
  refine (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 2*π by linarith only [pi_gt_three])).trans
    (hb.trans ?_)
  exact (mul_le_mul_of_nonneg_left hmean (mul_nonneg ht.1 hA)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hA) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux
end
