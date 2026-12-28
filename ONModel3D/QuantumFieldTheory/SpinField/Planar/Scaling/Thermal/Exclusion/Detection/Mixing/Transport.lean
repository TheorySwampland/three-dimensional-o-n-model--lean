module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Riesz

/-! Radial propagation from one plane. Exterior estimates against a
dense family of physical tests supply the norm of the initial state.
Later planes use the genuine lattice transition on separate heat levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open Selection.Threshold (Fiber level)
open Positive.Cross (Frame)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
    {r : ι → ℕ} {W : ι → Observable} {J : ℕ} {B a : ℝ}

/-- Only pure heat eigenvectors are compared under lattice evolution. -/
structure Transport (P : Fiber) (χ : P.Charge) (l : Filter ι) (r : ι → ℕ) (J : ℕ) where
  C : ℕ → Frame P l
  T : ℕ → P.E →L[ℝ] P.E
  contraction : ∀ k z, ‖T k z‖ ≤ ‖z‖
  injective : Function.Injective (T 0)
  commute : ∀ z, T 0 (P.project χ z) = P.project χ (T 0 z)
  positive : PositivePlane (C 0)
  eigen : ∀ k e, ∀ z ∈ level P.heat e, Advances (C 0) (C k)
    (fun i => distance (r i) (J+k) - distance (r i) J)
    (T 0 z) (T k (multiplier k e • z))

namespace Transport

variable (H : Transport P χ l r J)

theorem full (v : Resolution P) (k : ℕ) :
    Advances (H.C 0) (H.C k) (fun i => distance (r i) (J+k) - distance (r i) J)
      (H.T 0 (v.state 0)) (H.T k (v.state k)) := by
  have hv : HasSum v.mode (v.state 0) := by
    simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using v.expansion 0
  exact Advances.of_limit ((H.T 0).hasSum hv) ((H.T k).hasSum (v.expansion k))
    (Advances.sum (fun e => H.eigen k e _ (v.eigen e)))

theorem move {x y : P.E} {k : ℕ} (hs : ∀ᶠ i in l, DependsOn (W i) (box (r i) : Set Site))
    (hw : Observed (H.C 0) W (fun i => distance (r i) J) (H.T 0 x))
    (h : Advances (H.C 0) (H.C k) (fun i => distance (r i) (J+k) - distance (r i) J)
      (H.T 0 x) (H.T k y)) :
    Observed (H.C k) W (fun i => distance (r i) (J+k)) (H.T k y) := by
  have he (i : ι) : distance (r i) J ≤ distance (r i) (J+k) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hg := h.observed (hs.mono fun i hi => hi.mono (Finset.coe_subset.mpr
    (Critical.Cut.box_subset ((show r i ≤ 2*r i by omega).trans (distance_le _ _))))) hw
  simpa only [Nat.add_sub_of_le (he _)] using hg

variable [CompleteSpace P.E]

/-- Physical input for a free unit-cost class of readings at the first
plane. The dense exterior test family is independent of the reading. -/
def Initial (B : ℝ) : Prop :=
  ∃ Z : Set P.E, Dense Z ∧ ∀ W : ι → Observable, ∀ U > (0:ℝ),
    (∀ᶠ i in l, DependsOn (W i) (box (r i) : Set Site) ∧ (∀ σ, 0 ≤ W i σ) ∧
      prediction (W i) (r i) ≤ U) →
    ∃ η : P.E, Observed (H.C 0) W (fun i => distance (r i) J) η ∧
      ∀ z ∈ Z, |⟪η,z⟫_ℝ| ≤ B*U * ‖adjoint (H.T 0) z‖

def chart (hh : RegularHeat P) (hb : 0 ≤ B) (h : H.Initial B) : Chart P χ l r J B where
  C := H.C
  T := H.T
  contraction := H.contraction
  injective := H.injective
  commute := H.commute
  positive := H.positive
  expand W U hU hW := by
    obtain ⟨Z,hz,he⟩ := h
    obtain ⟨η,hη,ht⟩ := he W U hU hW
    obtain ⟨x,hx,hxy⟩ := recover H.injective (mul_nonneg hb hU.le) hz ht
    obtain ⟨v,hv⟩ := hh.resolve x
    rw [← hxy,← hv] at hη
    exact ⟨v,(congrArg norm hv).trans_le hx,fun k => H.move (hW.mono fun _ hi => hi.1) hη (H.full v k)⟩

theorem primary (hh : RegularHeat P) (hb : 0 ≤ B) (h : H.Initial B)
    (hs : ∀ᶠ i in l, DependsOn (W i) (box (r i) : Set Site))
    (hw : Observed (H.C 0) W (fun i => distance (r i) J) (H.T 0 (a • P.ground χ))) :
    (H.chart hh hb h).Primary W a :=
  fun k => H.move hs hw (H.eigen k _ _ ((level P.heat _).smul_mem _ (P.eigen χ)))

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
