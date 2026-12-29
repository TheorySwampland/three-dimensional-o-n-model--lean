module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! The reflected correction controls a local current on the level
filter by the same prediction and positive-field estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : ℕ → ℕ}

theorem Reflected.matching (h : Reflected ν u) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ M : ℕ, 128 ≤ M → ∀ᶠ r : ℕ in level u,
      ∀ i : Fin 3, ∃ P : Poly r, P.Bound ν d C ∧ P.OddBoth ∧
        prediction (Flow.J r i - P.eval) (M*r) ≤ C/(M:ℝ)^12 := by
  obtain ⟨d,C,hC,hc⟩ := h
  obtain ⟨B,hB,hb⟩ := poly_bound hν d hC
  obtain ⟨D,hD,hd,_⟩ := Period.clipped hν Current.bounded_twist
  obtain ⟨A,hA,ha⟩ := Shell.transfers hν Current.bounded_twist (show (0:ℝ) ≤ 12 by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  refine ⟨d,max C (A*(64^12*(D+B)+C)),hC.trans_le (le_max_left _ _),?_⟩
  intro M hM
  filter_upwards [hc M hM,(level_le u) hd,(level_le u) (eventually_gt_atTop 0),
    (level_le u) (eventually_ge_atTop n)] with r hp hj hr hrn i
  obtain ⟨P,hP,ho,hm⟩ := hp i
  have hu := Report.unit_pos hν hr
  refine ⟨P,hP.enlarge (le_max_left ..) hu.le,ho,?_⟩
  let X := Flow.J r i - P.eval
  have hx : IsBoundedObservable X := .of_continuous ((Flow.J_continuous r i).sub P.continuous)
  have hm' : 128*r ≤ M*r := Nat.mul_le_mul_right _ hM
  have hlim := hn (64*r) (by omega) (M*r) (by omega) X hx
    (P.residual_depends i _ (by omega)) (C*(r:ℝ)^12) (by positivity)
    (fun a hl ha => by simpa only [Real.rpow_ofNat] using hm a (by omega) ha)
  have h₁ : prediction X (64*r) ≤ D+B :=
    (predict_sub (Flow.J_continuous r i) P.continuous _).trans
      (add_le_add (hj i) (hb r hr P hP).2)
  simp only [Real.rpow_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hlim
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hr' 12)
  calc
    _ = ((M:ℝ)*r)^12*prediction X (M*r) := by unfold X; ring
    _ ≤ _ := hlim.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (64*(r:ℝ))^12 by positivity))
        le_rfl) hA.le).trans_eq (by ring))

theorem Reflected.localEstimate (h : Reflected ν u) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 128 ≤ M → ∀ᶠ r : ℕ in level u, Grid.Reads ν C M r := by
  obtain ⟨d,C,hC,hc⟩ := h.matching hν
  obtain ⟨B,hB,hb⟩ := Dose.odd_bound hν Current.bounded_twist d hC
  obtain ⟨A,hA,ha⟩ := Positive.exterior_bound Current.bounded_twist
  refine ⟨max B (A*C),hB.trans_le (le_max_left ..),?_⟩
  intro M hM
  have hg : Tendsto (fun r : ℕ => M*r) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by omega : 0 < M)) tendsto_id
  filter_upwards [(level_le u) (eventually_gt_atTop 0),hc M hM,(level_le u) hb,
    (level_le u) (hg.eventually ha)] with r hr hcur hpoly hpred R hR o t ht w hw hsup y hy hz i
  obtain ⟨P,hP,ho,he⟩ := hcur i
  have h₀ : 128*r ≤ M*r := Nat.mul_le_mul_right _ hM
  have hsmall : move y (box (128*r)) ⊆ move y (box (8*(M*r))) :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  have h₂ := hpoly R o t ht w hw hsup y (hsmall.trans hy) (fun _ hh => hz _ (hsmall hh)) P hP ho
  have h₁ : |Grid.read o t w y (Flow.J r i - P.eval)| ≤ A*(C/(M:ℝ)^12) :=
    (hpred R hR o t ht w hw hsup y hy hz _
      ((Flow.J_continuous r i).sub P.continuous) (P.residual_depends i _ (by omega))).trans
      (mul_le_mul_of_nonneg_left he hA.le)
  rw [Grid.read_sub (Flow.J_continuous r i) P.continuous] at h₁
  exact Stress.Fixed.Gap.Screen.combine h₁ h₂ (Report.unit_pos hν hr)
    (Finset.sum_nonneg fun i _ => Grid.response_nonneg o ht.le w i) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
