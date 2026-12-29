module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical

/-! A new record of the intrinsic thermal norm advances at the next
dyadic radius. The magnetic realization is extracted on the very
same sequence of proposed records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical Filter
open NonGaussian (betaChi)
open Thermal.Bond (State D D_pos D_antitone width)
open Thermal.Bond.Single
open Barrier.Compact (Retained)
open Equator.Rigid (Measured)
open Thermal.Dose.Recovery (candidate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {ρ γ : ℝ}

private theorem step_critical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f)
    (hρ : 0 < ρ) (hρ' : ρ < 3) (hγ : 0 ≤ γ)
    (hη : γ/(2:ℝ)^ρ < (1/2:ℝ)^(11/4:ℝ))
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
    (hp : Tendsto (fun i => price ρ (D ν) 1 (v i)) atTop atTop)
    (hr : ∀ i, record ρ (D ν) 1 (v i)) :
    ∃ i, γ * price ρ (D ν) 1 (v i) ≤ price ρ (D ν) 1 (v i+1) := by
  let N i := 4 * 2^(v i)
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun i => by
    change 2^(v i) ≤ 4 * 2^(v i)
    omega) ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp hv)
  obtain ⟨k,hk,hNk⟩ := strictMono_subseq_of_tendsto_atTop hN
  have hpos (i : ℕ) : 0 < (N ∘ k) i := by simp [N,Function.comp_apply]
  obtain ⟨l,Q,hl,hL,_,_⟩ := probe_extract hν hS hf (vanishing_reciprocal hNk hpos)
  let u := (N ∘ k) ∘ l
  let w i := v (k (l i))
  let h : Realizes ν S f u Q := ⟨hNk.comp hl,fun i => hpos (l i),hL⟩
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp' : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ha (i : ℕ) : width 1 (u i) = (2:ℝ)^(w i) := by
    simp only [u,N,w,Function.comp_apply,width,Nat.cast_mul,Nat.cast_ofNat,one_mul,Nat.cast_pow]
    ring
  have hb (i : ℕ) : width 2 (u i) = (2:ℝ)^(w i+1) := by
    simp only [u,N,w,Function.comp_apply,width,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,pow_succ']
    ring
  let C := (2:ℝ)^ρ
  have hC : 0 < C := Real.rpow_pos_of_pos zero_lt_two _
  have hwt : Tendsto (fun i => price ρ (D ν) 1 (w i)) atTop atTop :=
    hp.comp (hk.tendsto_atTop.comp hl.tendsto_atTop)
  have hm : ∀ᶠ i in p, Retained ν ρ C (u i) := by
    filter_upwards [(hwt.eventually (eventually_ge_atTop C⁻¹)).filter_mono hp'] with i hi
    constructor
    · simp only [ha]
      have he := mul_le_mul_of_nonneg_left hi hC.le
      rw [mul_inv_cancel₀ hC.ne'] at he
      simpa only [price,Nat.cast_one,mul_one,mul_assoc] using he
    · intro t ht ht'
      rw [ha] at ht' ⊢
      simpa only [price,Nat.cast_one,mul_one,mul_assoc,C] using
        history hρ (D_antitone hν) (fun x => (D_pos hν x).le) (Nat.one_pos)
          (hr (k (l i))) t (by simpa using ht) (by simpa [w] using ht')
  have g := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  have hsc := (hw.primary hν hS hf h.cluster).2.1
  have he := (Unit.standard hν hS hf hw h).2.1
  obtain ⟨x,hx,hStrong⟩ := Unit.measured hν hS hf hw h hp' hρ hρ' hC hm g
  have hq : γ/C < (1/2:ℝ)^(candidate f Q) := hη.trans_le
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he.le)
  obtain ⟨i,hi⟩ := (Unit.advance hν hS h hp' hsc (div_nonneg hγ hC.le) hq
    (hx.face hν hS hf hw h hsc) hStrong).exists
  rw [ha,hb] at hi
  rw [div_mul_eq_mul_div,div_lt_iff₀ hC] at hi
  refine ⟨k (l i),?_⟩
  have hpow : ((2:ℝ)^(w i+1))^ρ = C * ((2:ℝ)^(w i))^ρ := by
    rw [pow_succ',Real.mul_rpow (by positivity) (by positivity)]
  simp only [price,Nat.cast_one,mul_one,show v (k (l i)) = w i from rfl,hpow]
  nlinarith only [mul_le_mul_of_nonneg_left hi.le (show 0 ≤ ((2:ℝ)^(w i))^ρ by positivity)]

theorem cover_measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hρ : 11/4 < ρ) (hρ' : ρ < 3)
    (hb : ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun i => width 1 (u i) ^ ρ * D ν (width 1 (u i))) atTop atTop) :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, Retained ν ρ K n := by
  let C := (2:ℝ)^ρ
  let b := (1/2:ℝ)^(11/4:ℝ)
  let γ := (1+C*b)/2
  have hC : 0 < C := Real.rpow_pos_of_pos zero_lt_two _
  have hb' : 1 < C*b := by
    change 1 < (2:ℝ)^ρ * (1/2:ℝ)^(11/4:ℝ)
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_add zero_lt_two,← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hγ : 1 < γ := by unfold γ; linarith only [hb']
  have hη : γ / C < b := (div_lt_iff₀ hC).mpr (by rw [mul_comm b]; unfold γ; linarith only [hb'])
  exact cover hν (by linarith) hγ hb
    (step_critical hν hS hf hw (by linarith) hρ' (zero_lt_one.trans hγ).le hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
