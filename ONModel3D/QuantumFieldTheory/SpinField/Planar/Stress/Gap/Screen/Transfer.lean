module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! # From mirror matching to prediction matching at a fixed ratio -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {C D : ℝ} {d : ℕ}

theorem Poly.Bound.enlarge {P : Poly r} (h : P.Bound ν d C) (hle : C ≤ D)
    (hu : 0 ≤ Report.unit ν r) : P.Bound ν d D where
  size := h.size
  coeff i := (h.coeff i).trans hle
  term i := ⟨(h.term i).degree, fun j x =>
    ((h.term i).weight j x).trans (div_le_div_of_nonneg_right hle hu)⟩

theorem predict_sub {X Y : Observable} (hX : Continuous X) (hY : Continuous Y) (r : ℕ) :
    prediction (X - Y) r ≤ prediction X r + prediction Y r := by
  have hh : X - Y = X + (-1:ℝ) • Y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hh]
  refine (prediction_add_le (Y := (-1:ℝ) • Y) (.of_continuous hX)
    (.of_continuous (continuous_const.smul hY)) _).trans_eq ?_
  rw [prediction_smul, abs_neg, abs_one, one_mul]

theorem MirrorMatching.matching_of_prediction (h : MirrorMatching ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hJ : ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop,
      ∀ i, prediction (Flow.J r i) (64*r) ≤ D) : Matching ν := by
  obtain ⟨d, C, hC, hc⟩ := h
  obtain ⟨B, hB, hb⟩ := poly_bound hν d hC
  obtain ⟨D, hD, hd⟩ := hJ
  obtain ⟨A, hA, ha⟩ := Shell.transfers hν ht (show (0:ℝ) ≤ 12 by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp ha
  refine ⟨d, max C (A * (64^12 * (D + B) + C)), hC.trans_le (le_max_left _ _), ?_⟩
  intro M hM
  filter_upwards [hc M hM, hd, eventually_gt_atTop 0, eventually_ge_atTop n]
    with r hp hj hr hn' i
  obtain ⟨P, hP, ho, hm⟩ := hp i
  have hu := Report.unit_pos hν hr
  refine ⟨P, hP.enlarge (le_max_left ..) hu.le, ho, ?_⟩
  let X := Flow.J r i - P.eval
  have hx : IsBoundedObservable X :=
    .of_continuous ((Flow.J_continuous r i).sub P.continuous)
  have hm' : 128*r ≤ M*r := Nat.mul_le_mul_right _ hM
  have hlim := hn (64*r) (by omega) (M*r) (by omega) X hx
    (P.residual_depends i _ (by omega)) (C * (r:ℝ)^12) (by positivity)
    (fun h hl hu => by
      simpa only [Real.rpow_ofNat] using hm h (by omega) hu)
  have h₁ : prediction X (64*r) ≤ D + B :=
    (predict_sub (Flow.J_continuous r i) P.continuous _).trans
      (add_le_add (hj i) (hb r hr P hP).2)
  simp only [Real.rpow_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hlim
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hr' 12)
  calc
    _ = ((M:ℝ) * r)^12 * prediction X (M*r) := by unfold X; ring
    _ ≤ _ := hlim.trans ((mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h₁
          (show 0 ≤ (64 * (r:ℝ))^12 by positivity)) le_rfl) hA.le).trans_eq (by ring))

theorem MirrorMatching.matching (h : MirrorMatching ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hJ : Screen.Flow.Bounds ν) : Matching ν := by
  obtain ⟨D, hD, hd⟩ := hJ
  exact h.matching_of_prediction hν ht
    ⟨D, hD, hd.mono fun _ hr i => (hr i).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
