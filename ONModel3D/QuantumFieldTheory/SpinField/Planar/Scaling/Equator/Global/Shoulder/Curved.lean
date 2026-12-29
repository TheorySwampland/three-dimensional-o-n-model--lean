module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Enclose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A curved tip of radius εL is enclosed by two affine chains
in a box of horizontal radius 4√ε L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Real
variable {S : Finset Sweep.Site → ℝ} {α b : ℝ}

theorem curved (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hα : 0 < α) (ha : Estimate S .affine α) : Tip S .curved (α/2) := by
  intro K τ hK hτ
  let M := 16*(1+K)
  let F := Section.factor K M
  have hM : 16*(1+K) ≤ M := le_rfl
  have hm : 0 < M := by unfold M; positivity
  have hF : 1 ≤ F := Section.factor_ge hK hM
  have hf : 0 < F := zero_lt_one.trans_le hF
  obtain ⟨p₀,C,hp,hC,h⟩ := ha (K+2*M+K) (Section.ratio K M)
    (by positivity) (Section.ratio_mem hK hM)
  let δ := min (τ/(16*F)) (min p₀ (1/8)/(8*M))
  have ht := hτ.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hden : 0 < 1-(1/2:ℝ)^α :=
    sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hα)
  refine ⟨δ^2,(2*C)/(1-(1/2:ℝ)^α)*(8*M)^α,by positivity,by positivity,?_⟩
  rintro x L ε f A X hL ⟨hε,hε'⟩ ⟨p,hg⟩ hc hx hi
  have hr := Real.sqrt_pos.mpr hε
  have hv : √ε ≤ δ := (sqrt_le_iff).mpr ⟨hδ.le,hε'⟩
  have h₁ := (le_div_iff₀ (by positivity : 0 < 16*F)).mp (le_min_iff.mp hv).1
  have h₂ := (le_div_iff₀ (by positivity : 0 < 8*M)).mp (le_min_iff.mp hv).2

  let d := 4*√ε*L
  have hd : 0 < d := by unfold d; positivity
  have hroom : 4*Section.factor K M*d ≤ τ*L := by
    change 4*F*(4*√ε*L) ≤ τ*L
    linarith only [mul_le_mul_of_nonneg_right h₁ hL.le]
  have hd' : d ≤ τ*L := by
    change 4*F*d ≤ τ*L at hroom
    linarith only [hroom,mul_le_mul_of_nonneg_right hF hd.le,hd]
  have hdl : d ≤ L := by linarith only [hd',mul_le_mul_of_nonneg_right hτ.2 hL.le,hL]
  have hsize : 2*M*d/L = 8*M*√ε := by
    unfold d
    field_simp
    ring
  have hj : 2*M*d/L ≤ min p₀ (1/8) :=
    hsize.trans_le ((mul_comm ..).trans_le h₂)
  have hh : 2*ε*L < d/2 := by
    have hu : √ε < 1 := by
      linarith only [h₁,mul_le_mul_of_nonneg_left hF hr.le,hτ.2]
    have hm' := mul_lt_mul_of_pos_right hu hr
    rw [← sq,Real.sq_sqrt hε.le,one_mul] at hm'
    unfold d
    linarith only [mul_lt_mul_of_pos_right hm' hL]
  have hh' : d^2/L = 16*ε*L := by
    unfold d
    rw [mul_pow,mul_pow,Real.sq_sqrt hε.le]
    field_simp
    ring
  have hsub : Icc (-d) d ⊆ Icc (-(τ*L)) (τ*L) := Icc_subset_Icc (neg_le_neg hd') hd'
  have hg' : Chord.Control (fun z => f (x+z)) p d K L :=
    ⟨fun z hz => hg.slope z (hsub hz),fun z hz u hu => hg.error z (hsub hz) u (hsub hu)⟩

  refine (Read.enclose hs.submod he hg' hK hM hd hdl hε hh hh' hroom hc hx hi).trans ?_
  refine (Read.total hs he hg' hK hM hd hdl hj hC hα h).trans_eq ?_
  rw [hsize,Real.mul_rpow (by positivity) hr.le,Real.sqrt_eq_rpow,← Real.rpow_mul hε.le,
    show (1/2:ℝ)*α = α/2 by ring,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
