module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Patch
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-! Directed field perturbations may be convex combinations of
arbitrarily many one-window perturbations at the same price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)

variable {U : Finset Site} {X Y : Observable}

open Finset

variable {ι : Type} {α : Site → ℝ} {θ : ι → ℝ}

private theorem finite_mean (s : Finset ι) (v : ι → Observable)
    (hv : ∀ i ∈ s, IsBoundedObservable (v i)) :
    IsBoundedObservable (∑ i ∈ s, v i) ∧
      mean U α (∑ i ∈ s, v i) = ∑ i ∈ s, mean U α (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨.of_continuous continuous_const,by simp [Price.mean_eq]⟩
  | @insert i s hi ih =>
    have hx := hv i (mem_insert_self ..)
    obtain ⟨hb,he⟩ := ih fun j hj => hv _ (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,Price.mean_add _ _ hx hb,he]
    exact ⟨hx.add hb,rfl⟩

theorem convex_price (s : Finset ι) (v : ι → Observable)
    (ht : ∀ i ∈ s, 0 ≤ θ i) (hs : ∑ i ∈ s, θ i = 1)
    (hr : r ∈ Ioc (0:ℝ) 1) (hv : ∀ i ∈ s, Exponential U α (v i) r C)
    (hb : IsBoundedObservable X) (he : ∀ σ, X σ = ∑ i ∈ s, θ i * v i σ) :
    Exponential U α X r C := by
  let Y := fun i => θ i • envelope r (v i)
  obtain ⟨hY,hmean⟩ := finite_mean (U := U) (α := α) s Y (fun i hi =>
    (Price.envelope_bounded (hv i hi).bounded r).smul _)
  refine ⟨hr,hb,(Price.mean_mono _ _ (Price.envelope_bounded hb _) hY ?_).trans ?_⟩
  · intro σ
    have ha := abs_sum_le_sum_abs (fun i => θ i * v i σ) s
    simp only [abs_mul] at ha
    have hw (i) (hi : i ∈ s) : |θ i| = θ i := abs_of_nonneg (ht i hi)
    have hd : |X σ| ≤ ∑ i ∈ s, θ i * |v i σ| := by
      rw [he]
      exact ha.trans_eq (sum_congr rfl fun i hi => by rw [hw i hi])
    rw [envelope]
    have hm := hr.1
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (div_nonneg zero_le_two hm.le))).trans ?_
    have hj := convexOn_exp.map_sum_le (p := fun i => 2/r * |v i σ|) ht hs
      (fun _ _ => Set.mem_univ _)
    rw [mul_sum]
    rw [Finset.sum_apply]
    simp only [Y,Pi.smul_apply,smul_eq_mul,envelope]
    simpa only [smul_eq_mul,mul_left_comm (2/r)] using hj
  rw [hmean]
  calc
    _ ≤ ∑ i ∈ s, θ i * C := sum_le_sum fun i hi => by
      unfold Y
      rw [Price.mean_smul]
      exact mul_le_mul_of_nonneg_left (hv i hi).bound (ht i hi)
    _ = C := by rw [← sum_mul,hs,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
