module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Measured

/-! Two critical bonds of different directions have the same exterior
projection to leading order at every large radius. No mesh is fixed: a
sequence of exceptional radii would have a critical limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Uniqueness Uniqueness.Rank Uniqueness.Rank.Radial
open Uniqueness.Rank.Radial.Wall Uniqueness.Rank.Radial.Wall.Read
open Uniqueness.Rank.Radial.Wall.Read.Word Uniqueness.Rank.Radial.Wall.Read.Word.Unit
open Stress.Insertion.Radial hiding step
open Infrared hiding sample
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (vacuum base)
open Stress.Fusion.Odd (Full)
open Bond.Single
open Infrared.Correlation (Plane density density_eq Active tick tick_unit)
open Equator.Rigid (normalizedKernel normalizedLaw line Measured Growth normalized_regular)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Dose.Recovery (candidate)
open Outer (calibratedPulse)
open Bond (direction)
open Barrier.Compact (StrongOn Retained)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} (d : Fin 3)

private theorem width_four (n : ℕ) : Bond.width 1 (4*n) = n := by
  rw [Bond.width]
  push_cast
  ring

theorem same (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖axis d ν n - Bond.P ν n 0‖ ≤ ε * Bond.D ν n := by
  by_contra hbad
  obtain ⟨κ,hκ,hκ'⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hbad)
  let w (i : ℕ) := 4 * κ (i+1)
  have hws : StrictMono w := fun i j hij => by
    have : κ (i+1) < κ (j+1) := hκ (Nat.succ_lt_succ hij)
    unfold w
    omega
  have hwp (i : ℕ) : 0 < w i := by
    have : 0 < κ (i+1) := (Nat.zero_le (κ 0)).trans_lt (hκ (Nat.succ_pos i))
    unfold w
    omega
  obtain ⟨k,Q,hk,hl,_⟩ := probe_extract hν hS hf (vanishing_reciprocal hws hwp)
  have h : Realizes ν S f (w ∘ k) Q := ⟨hws.comp hk,fun i => hwp (k i),hl⟩
  have hQ := h.cluster
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hf hQ
  have g := Dose.Sphere.Scale.geometry hν hS hf h hs hc
  have hb := Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.recovers hν hS hf hw
  obtain ⟨K,hK,hm⟩ := Start.cover_measured hν hS hf hw (ρ := 23/8) (by norm_num) (by norm_num)
    (Dose.Recovery.record_diverges hν hf hb)
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hm' := (h.strict.tendsto_atTop.eventually hm).filter_mono hp
  have ha := Outer.seed_windows.inner
  have hs₁ := Outer.seed_support Q g (candidate f Q)
  have ha' := active_swap d ha
  have hs₂ : (calibratedPulse Q g (candidate f Q) (swapPair d Outer.seed)).supported (27/256) :=
    supported_swap d hs₁ rfl
  have h₁ := product_limit d hν hS hf hw h hp (by norm_num) (by norm_num) hK hm' g ha hs₁
    (by norm_num) (by norm_num)
  have h₂ := product_limit d hν hS hf hw h hp (by norm_num) (by norm_num) hK hm' g ha' hs₂
    (by norm_num) (by norm_num)
  rw [swapPair_swapPair] at h₂
  let x (i : ℕ) := ⟪(Bond.D ν (Bond.width 1 ((w ∘ k) i)))⁻¹ • axis d ν (Bond.width 1 ((w ∘ k) i)),
    direction ν (Bond.width 1 ((w ∘ k) i)) 0⟫_ℝ
  have hg := gain_pos hν hS hf hw h g ha
  have hg' := gain_pos hν hS hf hw h g ha'
  let q := gain Q g Outer.seed / gain Q g (swapPair d Outer.seed)
  have hq : 0 < q := div_pos hg hg'
  have hx₁ : Tendsto x p (𝓝 q⁻¹) := by
    have hh := h₁.const_mul q⁻¹
    rw [mul_one] at hh
    exact hh.congr fun i => inv_mul_cancel_left₀ hq.ne' _
  have hx₂ : Tendsto x p (𝓝 q) := by
    have hh := h₂.const_mul q
    rw [mul_one] at hh
    refine hh.congr fun i => ?_
    have he : gain Q g (swapPair d Outer.seed) / gain Q g Outer.seed = q⁻¹ := (inv_div _ _).symm
    rw [he]
    exact mul_inv_cancel_left₀ hq.ne' _
  have hq₁ : q = 1 := by
    have he := tendsto_nhds_unique hx₁ hx₂
    have hh := mul_inv_cancel₀ hq.ne'
    rw [he] at hh
    nlinarith only [hh,hq]
  rw [hq₁] at hx₂
  have hsq : Tendsto (fun i => 2 - 2 * x i) p (𝓝 0) := by
    simpa using (hx₂.const_mul 2).const_sub 2
  obtain ⟨i,hi⟩ := (hsq.eventually_lt_const (pow_pos hε 2)).exists
  apply hκ' (k i + 1)
  have hr : Bond.width 1 ((w ∘ k) i) = κ (k i + 1) := width_four _
  let r : ℝ := κ (k i + 1)
  have hD := Bond.D_pos hν r
  have hx : x i = ⟪(Bond.D ν r)⁻¹ • axis d ν r,(Bond.D ν r)⁻¹ • Bond.P ν r 0⟫_ℝ := by
    unfold x
    rw [hr]
    rfl
  have hn : ‖(Bond.D ν r)⁻¹ • axis d ν r - (Bond.D ν r)⁻¹ • Bond.P ν r 0‖^2 < ε^2 := by
    rw [norm_sub_sq_real,← hx,norm_smul,norm_smul,norm_axis d hν,Bond.norm_P hν,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne',one_pow]
    linarith only [hi]
  have hn' := lt_of_pow_lt_pow_left₀ 2 hε.le hn
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),inv_mul_lt_iff₀ hD] at hn'
  exact hn'.le.trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis
