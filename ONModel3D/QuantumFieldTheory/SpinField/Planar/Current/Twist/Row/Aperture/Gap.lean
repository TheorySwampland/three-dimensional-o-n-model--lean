module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Geometry
import Mathlib.Tactic.FieldSimp

/-! A sufficiently small terminal deficit forces a prescribed gain
of the second-harmonic volume weight. The outward comparison may
inspect a later radius than its two endpoints. Its fixed offset is
paid once, after iterating the comparison on the whole quiet interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Gap

open Filter NonGaussian NonGaussian.Mesh Threshold Qualification StatisticalMechanics.PhaseDiagram
open Scaling.Record.Axis (volumeWeight weight_pos axial_of_ratio density_lower)
open Scaling.Thermal.Length (X relative gap_eq)
open Scaling.Thermal.Length.Marked.Series (normalization deficit_mono)
open Scaling.Thermal.Length.Newton.Deficit (variance_upper)
open Region.Sparse (critical)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open IntegerCharge.Growth.History (State)

variable {p A C T ε ρ : ℝ} {m e : ℕ}

section

local notation "ν" => XY.freeState betaChi
local notation "D" => (fun i : ℕ => Charge.gap ν (2^i))
local notation "W" => volumeWeight ν

private theorem earlier (m : ℕ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ i : ℕ, D (i+m) < δ → D i < ε := by
  let M := (2:ℕ)^m
  let K := 54 * slidingConstant * (2 * slidingConstant * (M:ℝ)^5)
  have hM : 0 < M := by unfold M; positivity
  have hs := slidingConstant_pos
  have hK : 0 < K := by unfold K; positivity
  refine ⟨ε/K^2,by positivity,fun i h => ?_⟩
  let r := (2:ℕ)^i
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < M*r := Nat.mul_pos hM hr
  have hv (n : ℕ) : 0 < boxVariance (XY.freeState (critical:ℝ)) n :=
    boxVariance_pos free_at_chi n
  have hb : boxVariance ν (M*r) ≤ K * boxVariance ν r := by
    refine (variance_upper critical hR).trans ?_
    unfold K
    rw [mul_assoc (54 * slidingConstant),mul_assoc (54 * slidingConstant)]
    exact mul_le_mul_of_nonneg_left (normalization critical hr hM) (by positivity)
  change Charge.gap (XY.freeState (critical:ℝ)) (2^(i+m)) < _ at h
  rw [show 2^(i+m) = M*r by unfold M r; rw [pow_add,mul_comm],gap_eq critical hR,
    div_lt_iff₀ (by norm_num),div_lt_iff₀ (sq_pos_of_pos (hv _))] at h
  change Charge.gap (XY.freeState (critical:ℝ)) r < _
  rw [gap_eq critical hr,div_lt_iff₀ (by norm_num),div_lt_iff₀ (sq_pos_of_pos (hv _))]
  refine lt_of_le_of_lt (deficit_mono critical (Nat.le_mul_of_pos_left r hM)) (h.trans_le ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv _).le hb 2) (by positivity :
    0 ≤ ε/K^2*3)).trans_eq ?_
  field_simp
  rfl

private theorem repeat_step (hε : 0 < ε)
    (h : ∀ i : ℕ, 1 ≤ i → D (i+e) < ε → 2*W i ≤ W (i+m)) (q : ℕ) :
    ∃ δ > (0:ℝ), ∀ i : ℕ, 1 ≤ i → D (i+q*m+e) < δ → (2:ℝ)^q * W i ≤ W (i+q*m) := by
  induction q with
  | zero => exact ⟨1,one_pos,fun i _ _ => by simp⟩
  | succ q ih =>
    obtain ⟨η,hη,hi⟩ := ih
    obtain ⟨δ,hδ,hd⟩ := earlier m (lt_min hε hη)
    refine ⟨δ,hδ,fun i hi' hg => ?_⟩
    rw [Nat.succ_mul,← add_assoc] at hg
    have hl : D (i+q*m+e) < min ε η := hd _ (by
      rw [show i+q*m+e+m = i+q*m+m+e by omega]
      exact hg)
    rw [pow_succ',Nat.succ_mul,← add_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (hi i hi' (hl.trans_le (min_le_right ..))) zero_le_two).trans
      (h _ (by omega) (hl.trans_le (min_le_left ..)))

private theorem weight (i : ℕ) :
    W i = ((2:ℝ)^i)^3 * amplitude ν (2^i)^2 := by
  rw [volumeWeight,amplitude,Real.sq_sqrt (Charge.axial_nonneg free_at_chi _)]

private theorem delay (hC : 1 ≤ C)
    (hc : ∀ i : ℕ, Charge.Regular (amplitude ν) (-ρ) C (2^i)) (e : ℕ) :
    ∃ E > (0:ℝ), ∀ i : ℕ, W i ≤ E * W (i+e) := by
  let F := C * (((2:ℝ)^e)⁻¹)^(-ρ)
  have hF : 0 < F := by have := zero_lt_one.trans_le hC; unfold F; positivity
  refine ⟨F^2,by positivity,fun i => ?_⟩
  have hi : (2:ℕ)^i ≤ 2^(i+e) := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hc (i+e) (2^i) (one_le_pow₀ one_le_two) hi
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add,
    show (2:ℝ)^i / (2^i*2^e) = ((2:ℝ)^e)⁻¹ by field_simp] at h
  rw [weight,weight]
  have h₁ : (2:ℝ)^i ≤ 2^(i+e) := by exact_mod_cast hi
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (amplitude_pos free_at_chi _).le h 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  unfold F
  ring

private theorem scale (hp : 3/2 < p) (B : ℝ) :
    ∃ m : ℕ, 0 < m ∧ 2 * (B * ((2:ℝ)^m)^(3-p))^2 ≤ ((2:ℝ)^m)^3 := by
  have ht := (tendsto_rpow_atTop (by linarith only [hp] : 0 < 2*p-3)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and (ht.eventually_ge_atTop (2*B^2))).exists
  refine ⟨m,hm,?_⟩
  change 2 * B^2 ≤ ((2:ℝ)^m)^(2*p-3) at h
  rw [mul_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity),
    show 2*p-3+(3-p)*(↑(2:ℕ):ℝ) = ↑(3:ℕ) by push_cast; ring,Real.rpow_natCast]

private theorem doubling (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R) (hT : 0 < T) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : ℕ, relative betaChi i ≤ T * relative betaChi (i+m) →
      2 * W i ≤ W (i+m) := by
  obtain ⟨c,hc,hl⟩ := density_lower free_at_chi (by linarith only [hp]) hA hg 1
  simp only [one_mul] at hl
  let F := pointDecayConstant * A / c
  obtain ⟨m,hm,hs⟩ := scale hp (T*F)
  refine ⟨m,hm,fun i hi => ?_⟩
  have h₁ : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have h₂ : (2:ℕ)^i ≤ 2^(i+m) := Nat.pow_le_pow_right (by decide) (by omega)
  have ha := axial_of_ratio (Qualification.regular free_at_chi) h₁ (h₁.trans h₂) hA hc
    (hl _ (h₁.trans h₂)) ((div_le_iff₀ (boxSum_pos free_at_chi _)).mpr (hg _ _ h₁ h₂))
  have hx : (↑(2^(i+m):ℕ):ℝ) / ↑(2^i:ℕ) = (2:ℝ)^m := by
    push_cast
    rw [pow_add]
    field_simp
  rw [hx] at ha
  have hi' := axial_pos free_at_chi (2^i)
  have hj := axial_pos free_at_chi (2^(i+m))
  have hb := amplitude_pos free_at_chi (2^(i+m))
  have hu : amplitude ν (2^i) ≤ T*F * ((2:ℝ)^m)^(3-p) * amplitude ν (2^(i+m)) := by
    change amplitude ν (2^i) / axial ν (2^i) ≤
      T * (amplitude ν (2^(i+m)) / axial ν (2^(i+m))) at hi
    rw [← mul_div_assoc,div_le_div_iff₀ hi' hj] at hi
    apply le_of_mul_le_mul_right _ hj
    refine hi.trans ((mul_le_mul_of_nonneg_left ha (mul_pos hT hb).le).trans_eq ?_)
    unfold F
    ring
  rw [weight,weight,pow_add (2:ℝ),mul_pow]
  calc
    _ ≤ 2 * (((2:ℝ)^i)^3 * (T*F * ((2:ℝ)^m)^(3-p) * amplitude ν (2^(i+m)))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (amplitude_pos free_at_chi _).le hu 2) (by positivity)) zero_le_two
    _ = (2 * (T*F * ((2:ℝ)^m)^(3-p))^2) * (((2:ℝ)^i)^3 * amplitude ν (2^(i+m))^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity :
      0 ≤ ((2:ℝ)^i)^3 * amplitude ν (2^(i+m))^2)).trans_eq (by ring)

private theorem weaken (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R) (j : ℕ) :
    Charge.Regular (X betaChi) (1+1/16) (max 1 A) (2^j) := by
  intro r hr ht
  have hx : 0 < (r:ℝ)/↑(2^j:ℕ) := div_pos (Nat.cast_pos.mpr hr) (by positivity)
  have hy : (r:ℝ)/↑(2^j:ℕ) ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr ht)
  exact (hg _ r hr ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_ge hx hy
      (by linarith only [hp] : 1+1/16 ≤ p)) (by positivity) (hA.le.trans (le_max_right ..)))
    (boxSum_pos free_at_chi _).le)

end

/-- A fixed gain of any prescribed size in the charge volume weight
unless the deficit at the last radius is uniformly positive. -/
theorem step {ν : State} (hν : IsFreeBoundaryState betaChi ν) (hp : 3/2 < p)
    (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R) (M : ℝ) (hM : 0 < M) :
    ∃ k : ℕ, 0 < k ∧ ∃ ε > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      Charge.gap ν (2^j) < ε → M * volumeWeight ν (j-k) ≤ volumeWeight ν j := by
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hg ⊢
  have hu := weaken hp hA hg
  obtain ⟨T,hT,ht⟩ := Quiet.transfer (by norm_num : (0:ℝ) < 1/16)
    (by norm_num) (le_max_left ..) hu
  obtain ⟨m,hm,hb⟩ := doubling hp hA hg hT
  obtain ⟨ε,hε,e,he⟩ := ht m
  obtain ⟨C,hC,hc⟩ := Record.regular (by norm_num : (0:ℝ) < 1/16)
    (by norm_num) (le_max_left ..) hu (ρ := 3-1/32) (by norm_num) (by norm_num)
  obtain ⟨E,hE,hcost⟩ := delay hC hc e
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (M*E+1) (show (1:ℝ) < 2 by norm_num)
  have hq' : 0 < q := Nat.pos_of_ne_zero fun h => by
    rw [h,pow_zero] at hq
    linarith only [hq,mul_pos hM hE]
  obtain ⟨δ,hδ,hh⟩ := repeat_step (m := m) (e := e) hε
    (fun i hi hd => hb i (he i hi hd)) q
  refine ⟨q*m+e,by positivity,δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop (q*m+e)] with j hj hj'
  obtain ⟨i,hi,rfl⟩ : ∃ i, 1 ≤ i ∧ j = i+q*m+e := ⟨j-(q*m+e),by omega,by omega⟩
  rw [show i+q*m+e-(q*m+e) = i by omega]
  apply le_of_mul_le_mul_left _ hE
  rw [← mul_assoc,mul_comm E M]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hq] : M*E ≤ (2:ℝ)^q)
    (Scaling.Record.Axis.weight_pos free_at_chi i).le).trans ((hh i hi hj').trans (hcost _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Gap
