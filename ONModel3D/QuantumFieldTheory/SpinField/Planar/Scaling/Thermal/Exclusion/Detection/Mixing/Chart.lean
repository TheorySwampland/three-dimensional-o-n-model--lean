module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Radial

/-! One radial expansion for arbitrary positive readings of unit cost.
The input puts no charge restriction on those readings. The initial
plane and the source alone determine the charge of each portion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
    {r : ι → ℕ} {X W : ι → Observable} {J : ℕ} {B A U : ℝ}

structure Chart (P : Fiber) (χ : P.Charge) (l : Filter ι) (r : ι → ℕ) (J : ℕ) (B : ℝ) where
  C : ℕ → Frame P l
  T : ℕ → P.E →L[ℝ] P.E
  contraction : ∀ k z, ‖T k z‖ ≤ ‖z‖
  injective : Function.Injective (T 0)
  commute : ∀ z, T 0 (P.project χ z) = P.project χ (T 0 z)
  positive : PositivePlane (C 0)
  expand : ∀ W : ι → Observable, ∀ U > (0:ℝ),
    (∀ᶠ i in l, DependsOn (W i) (box (r i) : Set Site) ∧ (∀ σ, 0 ≤ W i σ) ∧
      prediction (W i) (r i) ≤ U) →
    ∃ v : Resolution P, ‖v.state 0‖ ≤ B*U ∧ ∀ k, Observed (C k) W
      (fun i => distance (r i) (J+k)) (T k (v.state k))

namespace Chart

variable (H : Chart P χ l r J B)

def Primary (X : ι → Observable) (A : ℝ) : Prop :=
  ∀ k, Observed (H.C k) X (fun i => distance (r i) (J+k))
    (H.T k (multiplier k (P.bottom χ) • A • P.ground χ))

theorem charge [l.NeBot] (ho : Order P χ) (hx : H.Primary X A)
    (h : ∀ i, Portion (X i) (r i) (W i)) {v : Resolution P}
    (hw : Observed (H.C 0) W (fun i => distance (r i) (J+0)) (H.T 0 (v.state 0))) :
    P.project χ (v.state 0) = v.state 0 := by
  obtain ⟨h₁,h₂⟩ := H.positive.cone ho (hx 0) hw h
  exact ho.reflect H.injective H.commute h₁ h₂ (by rw [map_smul,map_smul,P.own])

theorem expansion [l.NeBot] (ho : Order P χ) (ha : A ≠ 0)
    (hx : H.Primary X A) (hs : ∀ᶠ i in l, DependsOn (X i) (box (r i) : Set Site))
    (hw : ∀ i, Portion (X i) (r i) (W i)) (hu : 0 < U)
    (ht : ∀ᶠ i in l, prediction (W i) (r i) ≤ U) :
    Expansion P χ l X W r J (B*U) := by
  obtain ⟨v,hv,hk⟩ := H.expand W U hu
    (ht.mono fun i hi => ⟨(hw i).support,(hw i).nonneg,hi⟩)
  have hh := H.charge ho hx hw (hk 0)
  refine ⟨v.component hh,A,ha,hv,fun k => ⟨H.T k,H.contraction k,fun c => ?_⟩⟩
  have hm (i) : (box (r i) : Set Site) ⊆ box (distance (r i) (J+k)) :=
    Finset.coe_subset.mpr (Critical.Cut.box_subset
      ((show r i ≤ 2*r i by omega).trans (distance_le _ _)))
  have hp := (hx k).pairing (hk k) (hs.mono fun i hi => hi.mono (hm i))
    (.of_forall fun i => (hw i).support.mono (hm i))
  have hc := hp.limit c
  have hscale : c • (multiplier k (P.bottom χ) • A • P.ground χ) =
      multiplier k (P.bottom χ) • ((c*A) • P.ground χ) := by
    rw [smul_comm c,smul_smul c]
  rw [← map_smul,← map_sub,hscale] at hc
  exact hc

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
