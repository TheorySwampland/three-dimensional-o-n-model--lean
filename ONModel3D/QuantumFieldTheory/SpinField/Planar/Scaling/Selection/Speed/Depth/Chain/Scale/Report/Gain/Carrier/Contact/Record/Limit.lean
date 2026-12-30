module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Field.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized covariances of a sequence of averaged readings have a
limit. It decays faster than the sixth power of the distance, with a rate
which depends on the model only, and its total sum is zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Critical (RealTest)
open Filter Finset
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Outer)
open Letter.Packet.Field.Plane (pair price price_nonneg)
open LocalTest (regular)
open Meet.Restart (Layer.translate)
open scoped Topology

variable {ν : ProbabilityMeasure Ω}

theorem lag_unitary (ν : ProbabilityMeasure Ω) (m : ℕ) (d : ℝ) (e : Site) :
    (∫ σ, unitary ν m d σ * unitary ν m d (StatisticalMechanics.shift (node (2*m+1) 0 e) σ) ∂ν.toMeasure) =
      (d^2)⁻¹*lag ν m e := by
  rw [lag,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [unitary]
  rw [← inv_pow]
  ring

/-- A power of the block size times an exponential decays. -/
private theorem block_rate' {c C N : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
    C*(2*((2*n+1)^3*N))^4*exp (-(c*(n-6 : ℕ))) ≤ A*(n:ℝ)^(-(1:ℝ)) := by
  obtain ⟨B,hB,h⟩ := power_decay 13 hc
  refine ⟨C*(2*N)^4*2^12*exp (6*c)*B,?_⟩
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h₁ := h n hn₀.le
  have h₂ : exp (-(c/2*n)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h₃ : (n:ℝ)*((1+n)^12*exp (-(c*n))) ≤ B := by
    refine le_trans ?_ (h₁.trans (mul_le_of_le_one_right hB.le h₂))
    rw [pow_succ _ 12,mul_right_comm,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  have h₄ : (2*(n:ℝ)+1)^12 ≤ 2^12*(1+n)^12 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only) 12
  have h₅ : exp (-(c*(n-6 : ℕ))) = exp (6*c)*exp (-(c*n)) := by
    rw [← Real.exp_add,Nat.cast_sub hn]
    congr 1
    push_cast
    ring
  rw [Real.rpow_neg_one,h₅]
  have h₆ : (1+(n:ℝ))^12*exp (-(c*n)) ≤ B*(n:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hn₀,mul_comm]
    exact h₃
  have hK : 0 ≤ C*(2*N)^4*exp (6*c) := by positivity
  calc
    _ = C*(2*N)^4*exp (6*c)*((2*(n:ℝ)+1)^12*exp (-(c*n))) := by ring
    _ ≤ C*(2*N)^4*exp (6*c)*(2^12*(B*(n:ℝ)⁻¹)) := by
      refine mul_le_mul_of_nonneg_left ?_ hK
      refine (mul_le_mul_of_nonneg_right h₄ (Real.exp_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₆ (by positivity)
    _ = _ := by ring

/-- The constants depend on the model, the floor and the bounds M only. -/
theorem covariance_limit (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily} {q : RealTest}
    (hS : IsRawField S) (hq : q ≠ 0) : ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {Q : FieldLaw 2} {Δ : ℝ} {b : ℕ} (_ : Q ∈ clusterLaws ν S q) (v : Model Q Δ b A) (_ : Outer v)
      (M : ℕ → ℝ), ∃ α : ℝ, 3 < α ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ {κ δ : ℝ} {l : Ultrafilter ℕ} {L : ℕ → ℕ} {D : ℕ → ℝ} {p : ℕ → Letters A} {P : ∀ i, Sensor A 0 (L i)},
      Sequence ν v κ δ M l L D p P → δ ≤ δ₀ → ∃ C : Site → ℝ,
        (∀ e, Tendsto (fun i => (D i^2)⁻¹*lag ν (L i) e) l (𝓝 (C e))) ∧
        (∀ e, |C e| ≤ B*(1+‖e‖)^(-(2*α))) ∧ ∑' e, C e = 0 := by
  obtain ⟨δ₁,hδ₁,hbud⟩ := sequence_budget hν
  obtain ⟨δ₂,hδ₂,c,hc,hsplit⟩ := split_covariance hν
  obtain ⟨δ₃,hδ₃,c',hc',hout⟩ := outside_covariance hν
  obtain ⟨δ₄,hδ₄,hlim⟩ := sequence_limit hν hS hq
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),?_⟩
  intro A _ _ _ _ Q Δ b hQ v he M
  obtain ⟨N,d,E,hN,hd,hbud⟩ := hbud M
  obtain ⟨C₁,hC₁,hsplit⟩ := hsplit 5 (N 4) (hN 4)
  obtain ⟨C₂,hC₂,hout⟩ := hout 5 (N 4) (hN 4)
  obtain ⟨α,hα,hα',C₃,hC₃,hpair⟩ := silent_pair v he
  obtain ⟨C₄,hC₄,hprice⟩ := price_budget (hd 1 one_pos).1 8
  obtain ⟨B₁,hB₁,hdec⟩ := power_decay 8 hc
  have hE := (hd 1 one_pos).2
  refine ⟨α,hα,C₃*(C₄*E 1)^2 + C₁*B₁,by positivity,?_⟩
  intro κ δ l L D p P h hδ
  have hδ₁' := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂' := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₃' := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄' := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let V (i : ℕ) := (h.reported i).vector fun _ => unitary ν (L i) (D i)
  obtain ⟨x,hW,hdx,hsil,hzero⟩ := hlim hQ he h hδ₄' hd fun k hk => (hbud h hδ₁' k hk).2
  have h₄ := (hbud h hδ₁' 4 (by norm_num)).1
  let r (i : ℕ) (e : Site) : ℝ := (D i^2)⁻¹*lag ν (L i) e - ⟪V i,Layer.translate (h.homogeneous i) e (V i)⟫
  have hr (e : Site) : ∀ᶠ i in (l : Filter ℕ), r i e ∈ Set.Icc (-(C₁*exp (-(c*‖e‖)))) (C₁*exp (-(c*‖e‖))) := by
    filter_upwards [h₄] with i hi
    have h₁ := hsplit (h.reported i) hδ₂' (supported_unitary ν (L i) (D i)) (supported_unitary ν (L i) (D i))
      hi hi (h.homogeneous i) e
    rw [center_node,lag_unitary] at h₁
    exact abs_le.mp h₁
  have hex (e : Site) : ∃ y ∈ Set.Icc (-(C₁*exp (-(c*‖e‖)))) (C₁*exp (-(c*‖e‖))), Tendsto (fun i => r i e) l (𝓝 y) :=
    isCompact_Icc.ultrafilter_le_nhds (l.map fun i => r i e) (le_principal_iff.mpr (hr e))
  choose T hT hTl using hex
  have hTb (e : Site) : |T e| ≤ C₁*B₁*(1+‖e‖)^(-(2*α)) := by
    refine (abs_le.mpr (hT e)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    have h₁ := hdec ‖e‖ (norm_nonneg e)
    have h₂ : exp (-(c/2*‖e‖)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h₃ : 0 < 1+‖e‖ := by positivity
    have h₅ : exp (-(c*‖e‖)) ≤ B₁*(1+‖e‖)^(-(8:ℝ)) := by
      rw [Real.rpow_neg h₃.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      rw [show (8:ℝ) = (8:ℕ) by norm_num,Real.rpow_natCast]
      exact h₁.trans (mul_le_of_le_one_right hB₁.le h₂)
    exact h₅.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [norm_nonneg e]) (by linarith only [hα'])) hB₁.le)
  have hpl (e : Site) : Tendsto (fun i => ⟪V i,Layer.translate (h.homogeneous i) e (V i)⟫) l (𝓝 (pair v x x e)) :=
    hW.inner h.words (hW.translate h.homogeneous v.homogeneous e)
  have hpb (e : Site) : |pair v x x e| ≤ C₃*(C₄*E 1)^2*(1+‖e‖)^(-(2*α)) :=
    (hpair x hsil e).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (price_nonneg v x 8) (hprice v hdx) 2) hC₃) (Real.rpow_nonneg (by positivity) _))
  have hTs : Summable T := summable_decay (by linarith only [hα]) hTb
  have hTz : ∑' e, T e = 0 := by
    obtain ⟨A₁,hA₁⟩ := block_rate' (N := N 4) hc' hC₂.le
    refine total_zero hTs one_pos (A := A₁) ?_
    filter_upwards [hA₁,eventually_ge_atTop 27] with n hn hn'
    refine le_trans ?_ hn
    obtain ⟨Z,hZ,htame⟩ := tame_shell hν (2*n+2)
    have h₁ : Tendsto (fun i => |∑ e ∈ box n, r i e|) l (𝓝 |∑ e ∈ box n, T e|) :=
      (tendsto_finsetSum _ fun e _ => hTl e).abs
    refine le_of_forall_pos_le_add fun η hη => le_of_tendsto h₁ ?_
    let B₂ := max (Z 2) (Z 4)
    have hB₂ : 0 ≤ B₂ := (hZ 2).trans (le_max_left _ _)
    filter_upwards [h₄,h.scale.eventually_ge_atTop 1,h.size.eventually_gt_atTop 0,h.size.eventually_ge_atTop B₂,
      h.size.eventually_ge_atTop ((1+N 4)*(1+B₂)^2*2/η)] with i hi hL hD hDB hDη
    have ht := htame (L i) (fun _ => -(n:ℤ)) (fun _ => (n:ℤ)) hL fun j => ⟨by omega,by push_cast; omega⟩
    have h₂ := block_sum (η := η) (c := c') (C₁ := C₂) hν (h.reported i) (h.homogeneous i) hn' (hN 4) hB₂ hD hDB
      (by rw [div_le_iff₀ hη] at hDη; linarith only [hDη]) (fun k hk => by
        rcases mem_insert.mp hk with rfl | hk
        · exact (ht.size 2 (by norm_num)).trans (le_max_left _ _)
        · rw [mem_singleton.mp hk]
          exact (ht.size 4 (by norm_num)).trans (le_max_right _ _)) ht.measurable ht.bounded hi
      (fun hn hM hG hG' hG₄ => hout (h.reported i) hδ₃' (supported_unitary ν (L i) (D i)) hi hn hM hG hG' hG₄)
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun e _ => ?_))) h₂
    rw [lag_unitary]
  refine ⟨fun e => pair v x x e + T e,fun e => ?_,fun e => ?_,?_⟩
  · refine ((hpl e).add (hTl e)).congr fun i => ?_
    simp only [r]
    ring
  · refine (abs_add_le _ _).trans ((add_le_add (hpb e) (hTb e)).trans_eq ?_)
    ring
  · rw [hzero.summable.tsum_add hTs,hzero.tsum_eq,hTz,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
