module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import MaximalCorrelation.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Iterate

/-!
# Centered mirror bounds for general local tests

At a positive separation the axial maximal correlation estimate
controls each clipped term by its uniform bound. The remainders
are controlled only in the absolute prediction seminorm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading.Cluster

open Critical NonGaussian MeasureTheory Filter
open Construction Construction.WallGate
open Construction.Displacement
open Shell (mirror mirror_nonneg)
open Mesh.Grid (centered)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {R r s m k b : ℕ} {A B C D M U p σ K : ℝ}

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (long_axial_bound)
open Construction.WallGate.Thin (PowerOne)

theorem bounded_mirror (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hM : ∀ ω, |X ω| ≤ M) (hs : r ≤ s) :
    mirror ν (centered ν X) s ≤ 20 * ((r : ℝ)/s)^(1/2 : ℝ) * M := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hi := inBox_bounded ν hX hx
  have hmp : 0 ≤ M := (abs_nonneg _).trans (hM (exterior 0))
  have hv : variance X ν.toMeasure ≤ M^2 := by
    refine (variance_le_expectation_sq hi.memLp.aestronglyMeasurable).trans ?_
    have hh := integral_mono hi.memLp.integrable_sq (integrable_const (M^2)) fun ω =>
      (sq_abs (X ω)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM ω) 2)
    simpa only [Pi.pow_apply,integral_const,probReal_univ,one_smul] using hh
  have hb := long_axial_bound (Threshold.reflected hν).1 r (2*s) (by omega) 2 X
    (hi.mono fun _ h => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact mem_box_norm.mp h))
  push_cast at hb
  apply le_of_sq_le_sq _ (by positivity)
  rw [centered_square hν hi hs, Displacement.square hν hi hs, add_sub_cancel_right,
    mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine hb.trans (mul_le_mul ?_ hv (variance_nonneg _ _) (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hs']
  nlinarith only [hs', mul_le_mul_of_nonneg_right hr' hs'.le]

def Step (b : ℕ) (M p : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ X, IsBoundedObservable X → DependsOn X (box r : Set Site) →
    ∃ Y : Observable, IsBoundedObservable Y ∧ DependsOn Y (box (b*r) : Set Site) ∧
      (∀ σ, |Y σ| ≤ M * prediction X r) ∧
      prediction (X-Y) (b*r) ≤ (2 * (b : ℝ) ^ p)⁻¹ * prediction X r

theorem step_of_power (ht : Current.BoundedTwist) (h : PowerOne σ C K)
    (hσ : 0 < σ) (hp : p < 2*σ) :
    ∃ b : ℕ, 16 ≤ b ∧ ∃ M : ℝ, 0 < M ∧ Step b M p := by
  obtain ⟨A, hA, ha⟩ := heatedPinning ht
  obtain ⟨d, hd, hd', hsmall, hbound⟩ := ratio_choice hσ hp C K A
  refine ⟨2*d, by omega, A*A, mul_pos hA hA, fun r hr X hx hs => ?_⟩
  have hgap : 8*r < 2*d*r := Nat.mul_lt_mul_of_pos_right (by omega) hr
  have hw := wall_response h hr hd hd'
  have hu := Hole.hole_of_cross (by omega : 4*r+1 < 2*d*r) hw hsmall
  have hv := ha betaChi Threshold.betaChi_pos.le le_rfl r hr
  obtain ⟨Y, hYb, hY, hsup, hres, _, _⟩ := Trim.clip_step hr hgap hA hA hv.1
    (hv.2 _ (by omega)) hu hx hs
  exact ⟨Y, hYb, hY, hsup,
    hres.trans (mul_le_mul_of_nonneg_right hbound (prediction_nonneg X r))⟩

private theorem iterate_all (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hA : 0 < A) (hC : 0 < C) (hk : 9 ≤ k) (hb : 16 ≤ b)
    (hc : A * ((k : ℝ)*b)^p ≤ C) (hc' : 2*U*M*(b:ℝ)^p ≤ C)
    (hbase : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8*r < s → mirror ν X s ≤ A * prediction X r)
    (hstep : Step b M p)
    {R : ℕ} (hR : 0 < R)
    (hbound : ∀ r : ℕ, R ≤ r → ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box r : Set Site) → ∀ W : ℝ, (∀ σ, |X σ| ≤ W) →
      ∀ s : ℕ, k*r ≤ s → mirror ν (centered ν X) s ≤ U * ((r : ℝ)/s)^p * W)
    (s : ℕ) :
    ∀ r : ℕ, R ≤ r → k*r ≤ s → ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box r : Set Site) →
      mirror ν (centered ν X) s ≤ C * ((r : ℝ)/s)^p * prediction X r := by
  suffices ∀ d r : ℕ, s-r = d → R ≤ r → k*r ≤ s → ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box r : Set Site) →
      mirror ν (centered ν X) s ≤ C * ((r : ℝ)/s)^p * prediction X r from
    fun r => this (s-r) r rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hd hr hs X hX hl
    have hr' := hR.trans_le hr
    have h8 : 8*r < s := (Nat.mul_lt_mul_of_pos_right (by omega : 8 < k) hr').trans_le hs
    have hx := inBox_bounded ν hX hl
    by_cases h : s < k*(b*r)
    · exact (centered_le hν hx (by omega)).trans
        ((hbase r hr' X hX.1 hx.memLp hl s h8).trans
          (mul_le_mul_of_nonneg_right (base_le hp hA hc (by omega) h) (prediction_nonneg X r)))
    have hkr := le_of_not_gt h
    have hbr : r < b*r := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < b) hr'
    have hbs := (Nat.le_mul_of_pos_left (b*r) (by omega : 0 < k)).trans hkr
    obtain ⟨Y, hY, hD, hW, hres⟩ := hstep r hr' X hX hl
    have hl' := subtract (hx.enlarge hbr.le).dependsOn hD
    have hd' : s - b*r < d := by omega
    have hz := ih (s-b*r) hd' (b*r) rfl (hr.trans hbr.le) hkr _ (hX.sub hY) hl'
    have hy := hbound _ (hr.trans hbr.le) Y hY hD _ hW s hkr
    have he := centered_add ν hY (hX.sub hY)
    rw [show Y + (X-Y) = X by abel] at he
    rw [he]
    have h₁ := (inBox_bounded ν hY hD).centered
    have h₂ := (inBox_bounded ν (hX.sub hY) hl').centered
    refine (Shell.mirror_add_le hν h₁.measurable h₁.memLp h₁.dependsOn h₂.measurable h₂.memLp
      h₂.dependsOn hbs).trans ?_
    exact (add_le_add hy (hz.trans (mul_le_mul_of_nonneg_left hres (by positivity)))).trans
      (step_le (by omega) hc' (prediction_nonneg X r))

theorem mirror_decay (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ r s : ℕ, 1 ≤ r → 9*r ≤ s →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
      mirror ν (centered ν X) s ≤ C * ((r:ℝ)/s)^(1/2 : ℝ) * prediction X r := by
  obtain ⟨σ,C,K,hσ,_,_,hc,_⟩ := Thin.power ht
  obtain ⟨b,hb,M,hM,hstep⟩ := step_of_power ht hc (by linarith)
    (by linarith : (1/2:ℝ) < 2*σ)
  obtain ⟨A,hA,hbase⟩ := Shell.mirror_bound_of_twist hν ht
  have hb' : 0 < b := by omega
  let D := max (A * ((9:ℝ)*b)^(1/2 : ℝ)) (2*20*M*(b:ℝ)^(1/2 : ℝ))
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < A * ((9:ℝ)*b)^(1/2 : ℝ))
    (le_max_left ..)
  refine ⟨D,hD,fun r s hr hs X hX hx => ?_⟩
  refine iterate_all hν (by norm_num : (0:ℝ) < 1/2) hA hD (le_refl 9) hb
    (by rw [Nat.cast_ofNat]; exact le_max_left ..)
    (U := 20) (le_max_right ..) hbase hstep (R := 1) one_pos ?_ s r hr hs X hX hx
  exact fun r hr X hX hx _ hm s hs => bounded_mirror hν hr hX hx hm (by omega)

/-! ## Transfer to a concentric enclosing wall -/

theorem bounded_centered (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) : IsBoundedObservable (centered ν X) :=
  hX.sub (.of_continuous continuous_const)

theorem centered_support (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hx : DependsOn X (box r : Set Site)) :
    DependsOn (centered ν X) (box r : Set Site) :=
  fun _ _ he => congrArg (· - (∫ τ, X τ ∂ν.toMeasure)) (hx he)

theorem pred_center (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hm : mirror ν X (9*r) ≤ A * prediction X r)
    (hc : prediction X (5*r) ≤ C * prediction X r) :
    prediction (centered ν X) (5*r) ≤ (A+C) * prediction X r := by
  let c := ∫ σ, X σ ∂ν.toMeasure
  have he : |c| ≤ A * prediction X r := by
    refine le_trans ?_ hm
    apply le_of_sq_le_sq _ (mirror_nonneg ..)
    rw [sq_abs]
    unfold c
    apply sub_nonneg.mp
    rw [← centered_square hν (inBox_bounded ν hX hx) (by omega : r ≤ 9*r)]
    exact sq_nonneg _
  have hK : IsBoundedObservable (fun _ => -c) := .of_continuous continuous_const
  have hk : prediction (fun _ => -c) (5*r) ≤ |c| := by
    refine (prediction_le_integral (by positivity) hK.1 (hK.integrable _)).trans_eq ?_
    simp
  rw [show centered ν X = X + (fun _ => -c) from funext fun _ => sub_eq_add_neg _ _,
    add_mul,add_comm (A * _)]
  exact (prediction_add_le hX hK _).trans (add_le_add hc (hk.trans he))

def Gain (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 10*r ≤ s →
    ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
      prediction (centered ν X) s ≤ C * Real.sqrt ((r:ℝ)/s) * prediction X r

theorem gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ Gain ν C := by
  obtain ⟨A,hA,ha⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨B,hB,hb⟩ := mirror_decay hν ht
  obtain ⟨C,hC,hc⟩ := predictionComparison ht
  obtain ⟨D,hD,hd⟩ := Shell.transfers hν ht (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨D * (Real.sqrt 5 * (A+C) + B),by positivity,?_⟩
  obtain ⟨R,hR⟩ := eventually_atTop.mp hd
  filter_upwards [hc, eventually_gt_atTop 0, eventually_ge_atTop R] with r hc' hr hr' s hs X hX hx
  have hi := inBox_bounded ν hX hx
  have hp := prediction_nonneg X r
  have hu := pred_center hν hr hX hx (ha r hr X hX.1 hi.memLp hx _ (by omega))
    (hc' X hX hx _ (by omega))
  have hv : ∀ i : ℕ, 2*(5*r) ≤ i → i ≤ s →
      (i:ℝ)^(1/2 : ℝ) * mirror ν (centered ν X) i ≤
        B * Real.sqrt r * prediction X r := by
    intro i hi' _
    refine (mul_le_mul_of_nonneg_left (hb r i hr (by omega) X hX hx) (by positivity)).trans_eq ?_
    have hi₀ : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_div (by positivity)]
    have hx' := Real.sqrt_pos_of_pos hi₀
    field_simp
  have hd' := hR (5*r) (by omega) s (by omega) _ (bounded_centered ν hX)
    (centered_support ν (hx.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))))
    (B * Real.sqrt r * prediction X r) (by positivity) hv
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Nat.cast_mul,Nat.cast_ofNat,
    Real.sqrt_mul (by positivity)] at hd'
  have hs₀ := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < s) : 0 < (s:ℝ))
  rw [Real.sqrt_div (by positivity)]
  apply le_of_mul_le_mul_left _ hs₀
  refine hd'.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl) hD.le).trans_eq ?_)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading.Cluster
end
