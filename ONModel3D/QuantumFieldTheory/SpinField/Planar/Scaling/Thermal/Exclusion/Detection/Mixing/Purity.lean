module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Tested

/-! An exterior estimate and local approximation on the observed
plane suffice for the full-space hypothesis at the first radius. In
particular approximation is needed only for nonnegative readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Wall (Observable)
open Positive.Cross (Frame wave)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {P : Fiber}
    {r p : ι → ℕ} {B : ℝ} {χ : P.Charge} {J : ℕ}

def Local (C : Frame P l) (r p : ι → ℕ) : Prop :=
  ∀ W : ι → Observable, ∀ U > (0:ℝ),
    (∀ᶠ i in l, DependsOn (W i) (box (r i) : Set Site) ∧ (∀ σ, 0 ≤ W i σ) ∧
      prediction (W i) (r i) ≤ U) →
    Approximable C (fun i => wave (p i) (W i))

theorem Transport.initial [CompleteSpace P.E] (H : Transport P χ ↑u r J)
    (ht : Current.BoundedTwist) (hr : ∀ᶠ i in u, 2 ≤ r i) (hj : 3 ≤ J) (hb : 0 ≤ B)
    (h : Tested (H.C 0) (H.T 0) r (fun i => distance (r i) J) B)
    (hl : Local (H.C 0) r (fun i => distance (r i) J)) : H.Initial B := by
  refine ⟨Set.univ,dense_univ,fun W U hU hw => ?_⟩
  have hp : ∀ᶠ i in u, 8*r i < distance (r i) J := by
    filter_upwards [hr] with i hi
    have h' := Nat.mul_le_mul_right (2*r i) (Nat.pow_le_pow_right
      (by decide : 0 < 2) hj)
    unfold distance
    omega
  have hw' : Priced (u : Filter ι) r (fun i => ⇑(W i)) U :=
    hw.mono fun i hi => ⟨.of_continuous (W i).continuous,hi.1,hi.2.2⟩
  obtain ⟨x,hx,hη⟩ := h.factor ht hr hp H.injective hb hU hw'
  simp only [borel_wave] at hη
  have hs := hη.strong (hl W U hU hw)
  refine ⟨H.T 0 x,⟨((H.C 0).norm _).congr_dist ?_,?_⟩,fun z _ => ?_⟩
  · refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hs
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  · rw [← real_inner_self_eq_norm_sq]
    exact hη _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
