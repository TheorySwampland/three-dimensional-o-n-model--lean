module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Scale

/-! Exterior tests of the scaled calibrated vector give a lower bound
for the predicted norm at the next wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open Thermal.Bond
open Thermal.Bond.Single
open Barrier.Compact (StrongOn from_strong)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
    {Δ γ k : ℝ} {l : Filter ℕ} {v : Magnetic Q}

private theorem exterior_pair_two (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) {n : ℕ} (hn : 0 < n) {F : Thermal.Bond.Test} (hF : Outside (1/2:ℝ) F) :
    let Y := Thermal.Bond.read ν hS f (reciprocal n hn) F
    ⟪direction ν (width 1 n) 0,Y⟫_ℝ =
      (D ν (width 1 n))⁻¹ * ⟪P ν (width 2 n) 0,Y⟫_ℝ := by
  intro Y
  have h₁ : Outside ((1:ℝ)/4) F := Outer.outside (by norm_num) hF
  have h₂ : Outside ((2:ℝ)/4) F := by convert hF using 1; norm_num
  rw [direction,real_inner_smul_left,← predicted_heat,
    Barrier.orthogonal hν hS f hn h₁,← predicted_heat,
    Barrier.orthogonal hν hS f hn h₂]

theorem advance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Realizes ν S f u Q) (hk : l ≤ atTop) (hs : Scales Q Δ)
    (hγ : 0 ≤ γ) (hγ' : γ < k)
    (hv : Face hs (integrableWords_of_limit h.limit) v k)
    (ht : StrongOn hS f h.pos l (fun i => direction ν (width 1 (u i)) 0) v) :
    ∀ᶠ i in l, γ * D ν (width 1 (u i)) < D ν (width 2 (u i)) := by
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
  filter_upwards [hlim.eventually_const_lt (sub_pos.mpr hstrict)] with i hi
  have hD := D_pos hν (width 1 (u i))
  have hle : ⟪direction ν (width 1 (u i)) 0,Y i⟫_ℝ ≤
      (D ν (width 1 (u i)))⁻¹ * (D ν (width 2 (u i)) * ‖Y i‖) := by
    rw [exterior_pair_two hν hS f (h.pos i) hOut]
    exact mul_le_mul_of_nonneg_left
      ((real_inner_le_norm _ _).trans_eq (congrArg (· * ‖Y i‖) (norm_P hν _ _))) (inv_nonneg.mpr hD.le)
  apply lt_of_not_ge
  intro hb
  have hc : (D ν (width 1 (u i)))⁻¹ * (D ν (width 2 (u i)) * ‖Y i‖) ≤ γ * ‖Y i‖ := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rwa [← div_eq_inv_mul,div_le_iff₀ hD]
  exact (not_lt_of_ge (hle.trans hc)) (sub_pos.mp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit
end
