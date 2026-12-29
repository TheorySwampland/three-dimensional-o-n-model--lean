module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Variable.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Advance

/-! The same calibrated exterior test compares the next prediction
of a moving dipole with its original wall normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open Thermal.Bond
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn from_strong)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped Topology InnerProductSpace

local notation "wallSource" => Thermal.Bond.Single.Barrier.Compact.Variable.source

variable {ν : State} {S : LatticeFamily} {f : RealTest} {u r t : ℕ → ℕ} {Q : FieldLaw 2}
    {Δ γ k ρ K M : ℝ} {p : Ultrafilter ℕ} {v : Magnetic Q}

private theorem pair_next (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) {n : ℕ} (hn : 0 < n) (X : Observable) {F : Thermal.Bond.Test}
    (hF : Outside (1/2:ℝ) F) :
    let Y := Thermal.Bond.read ν hS f (reciprocal n hn) F
    ⟪wallSource ν n X,Y⟫_ℝ =
      (DX ν X (width 1 n))⁻¹ * ⟪predicted ν (width 2 n) X,Y⟫_ℝ := by
  intro Y
  have h₁ : Outside ((1:ℝ)/4) F := Outer.outside (by norm_num) hF
  have h₂ : Outside ((2:ℝ)/4) F := by convert hF using 1; norm_num
  rw [Thermal.Bond.Single.Barrier.Compact.Variable.source,real_inner_smul_left,
    Barrier.orthogonal hν hS f hn h₁,Barrier.orthogonal hν hS f hn h₂]

private theorem advance_of_face (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop) (hs : Scales Q Δ)
    (hγ : 0 ≤ γ) (hγ' : γ < k) (hv : Face hs (integrableWords_of_limit h.limit) v k)
    {X : ℕ → Observable}
    (hD : ∀ᶠ i in p, 0 < DX ν (X i) (width 1 (u i)))
    (ht : StrongOn hS f h.pos p (fun i => wallSource ν (u i) (X i)) v) :
    ∀ᶠ i in p, γ * DX ν (X i) (width 1 (u i)) < DX ν (X i) (width 2 (u i)) := by
  let s : Spacing := ⟨2,zero_lt_two⟩
  let δ := (k-γ)/(2*(1+γ))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hγ') (by positivity)
  have hd : (1+γ)*δ = (k-γ)/2 := by
    unfold δ
    field_simp [show 1+γ ≠ 0 by positivity]
  have hw : Germ 2 (action hs s v) := by
    simpa only [s,Subtype.coe_mk,mul_one] using Collar.move hs s hv.1
  obtain ⟨F,hF,hclose⟩ := hw.approx hδ
  have hOut := Outer.annular (by norm_num : (1/2:ℝ) ≤ 2/4) hF
  have hn : ‖action hs s v‖ = 1 := (LinearIsometry.norm_map _ _).trans hv.2.1
  have hnorm : ‖probe Q F‖ ≤ 1+δ := by
    refine (norm_le_norm_sub_add (probe Q F) (action hs s v)).trans ?_
    rw [norm_sub_rev,hn,add_comm]
    exact add_le_add_right hclose.le _
  have hpair : k-δ ≤ ⟪v,probe Q F⟫_ℝ := by
    have he := (abs_real_inner_le_norm v (action hs s v-probe Q F)).trans
      (mul_le_mul_of_nonneg_left hclose.le (norm_nonneg _))
    rw [hv.2.1,one_mul,inner_sub_right,hv.2.2.1] at he
    linarith only [(le_abs_self _).trans he]
  have hstrict : γ * ‖probe Q F‖ < ⟪v,probe Q F⟫_ℝ := by
    refine (mul_le_mul_of_nonneg_left hnorm hγ).trans_lt (lt_of_lt_of_le ?_ hpair)
    nlinarith only [hd,hγ']
  let Y i := Thermal.Bond.read ν hS f (reciprocal (u i) (h.pos i)) F
  have hY := from_strong hk (Thermal.Bond.strong_read hS f h.pos ν Q F)
  have hlim := (ht.inner h.limit.1 hk hY).sub ((hY.norm h.limit.1 hk).const_mul γ)
  filter_upwards [hlim.eventually_const_lt (sub_pos.mpr hstrict),hD] with i hi hDi
  have hle : ⟪wallSource ν (u i) (X i),Y i⟫_ℝ ≤
      (DX ν (X i) (width 1 (u i)))⁻¹ * (DX ν (X i) (width 2 (u i)) * ‖Y i‖) := by
    rw [pair_next hν hS f (h.pos i) (X i) hOut]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hDi.le)
  apply lt_of_not_ge
  intro hb
  have hc : (DX ν (X i) (width 1 (u i)))⁻¹ * (DX ν (X i) (width 2 (u i)) * ‖Y i‖) ≤
      γ * ‖Y i‖ := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rwa [← div_eq_inv_mul,div_le_iff₀ hDi]
  exact (not_lt_of_ge (hle.trans hc)) (sub_pos.mp hi)

theorem variable_advance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3)
    (hK : 0 < K) (hM : 0 < M) (hT : Tendsto r (p : Filter ℕ) atTop)
    (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ht : ∀ i, 0 < t i) (h₈ : ∀ᶠ i in p, 8 ≤ t i) (hl : ∀ᶠ i in p, t i ≤ r i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (Read.Word.Start.bounded ν hS f (ht i)))
    (hγ : 0 ≤ γ) (hγ' : γ < (1/2:ℝ)^(candidate f Q)) :
    ∀ᶠ i in p, γ * DX ν (Read.Word.Start.bounded ν hS f (ht i)) (width 1 (u i)) <
      DX ν (Read.Word.Start.bounded ν hS f (ht i)) (width 2 (u i)) := by
  have g := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  obtain ⟨v,hv,hStrong⟩ := variable_measured hν hS hf hw h hk hρ hr hK hM hT hroom ht h₈ hl ha g
  have hsc := (hw.primary hν hS hf h.cluster).2.1
  exact advance_of_face hν hS h hk hsc hγ hγ' (hv.face hν hS hf hw h hsc)
    ((ha.and (hT.eventually_gt_atTop 0)).mono (fun i hi => hi.1.pos hK hM hi.2)) hStrong

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit
end
