module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Coordinates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Choose one clearance depth per radius. A polynomial in the radius pays for the early translates and the delay before the exponential estimate starts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Track fraction shrink shrink_eq within beyond band
  tiled component_mem add_tangent variation_cost)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Meet.Reading (Hilbert)
open Carrier.Balance (NormLE FixedOn)
open Spectrum (Base Admitted)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n k j r t : ℕ} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {x : Base β K q} {F : Hilbert q}
    {R s : Spacing} {α κ d D c C b B e E : ℝ}
    {H X Z : Field 2 → ℝ} {V : Field 2 → A → ℝ} {Y : ℕ → Field 2 → ℝ}

open Letter.Packet.Field.Annulus (ratio ratio_pos ratio_lt volume volume_eq coordinates)
open Recovery.Layer.Band.Tree (width_extent)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real (exp)
open Scene (damage damage_one)

theorem early (x : Base β K q) (hk : 0 < k) (hF : NormLE q k D F) (t : ℕ) :
    NormLE q k (((width m:ℝ)^t)^3 * D) ((x.step^t) F) := by
  have he : ((box m).card:ℝ)^t = ((width m:ℝ)^t)^3 := by
    rw [box_card,Nat.cast_pow,← pow_mul,Nat.mul_comm 3 t,pow_mul]
    rfl
  rw [← he]
  exact Spectrum.power_bound x hk hF t

/-- A single set of constants works at all moment orders for which the two input
estimates hold with the indicated rates and prices. -/
def Rates (m : ℕ) (R : Spacing) (κ α d C B : ℝ) (a : ℕ) (c E : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {x : Base β K q} (v : Scene x R κ) {k : ℕ}, 2 ≤ k →
    Packet.Damped v.μ v.u β (G v.Δ K v.W) k d B →
    ∀ (r : ℕ) (F : Hilbert q), Admitted x F → FixedOn x.strict r F → v.Fades r F k α C →
    ∀ D : ℝ, NormLE q (4*k) D F → ∀ t : ℕ,
      NormLE q k (E*(1+(r:ℝ))^a*exp (-(c*t))*D) ((x.step^t) F)

theorem rates (hm : 2 < (width m:ℝ)) (R : Spacing) (hκ : 0 < κ) (ha : 3 < α)
    (hd : 0 < d) (hC : 1 ≤ C) (hB : 1 ≤ B) :
    ∃ (a : ℕ) (c E : ℝ), 0 < c ∧ 0 < E ∧ Rates m R κ α d C B a c E := by
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
    (ratio_lt hm ha))
  have hb₀ : 0 < b := (ratio_pos m α).trans (max_lt_iff.mp hb).2
  obtain ⟨a,P,hP,hk⟩ := coordinates hm (half_pos R.property) hb₀ hb'
  let L := damage m κ C B d b
  have hL : 1 ≤ L := damage_one hκ hC hB (max_lt_iff.mp hb).1
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨a,-Real.log b,L*P+1,neg_pos.mpr (Real.log_neg hb₀ hb'),by positivity,?_⟩
  intro A _ _ _ _ q β K x v k h₂ hD n F h hf hs D hv t
  have hp : 0 < k := by omega
  have hx : NormLE q k D F := Carrier.lp_exponent (by omega) hv
  have hd' := lpNorm_nonneg.trans hv.2
  rw [exp_pow,neg_neg,Real.exp_log hb₀,add_comm (1:ℝ)]
  refine (show NormLE q k (L*P*((n:ℝ)+1)^a*b^t*D) ((x.step^t) F) from ?_).mono ?_
  · refine ⟨(early x hp hx t).1,?_⟩
    obtain ⟨l,hl₀,hs',hv'⟩ := hk n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl₀.ne'
    rw [Nat.succ_eq_add_one,← volume_eq] at hv'
    have hw : 2*((n:ℝ)+1)/(width (extent m j):ℝ) < R.val/2 := by
      rw [width_extent,Nat.cast_pow]
      exact hs'
    have hm' := mul_le_mul_of_nonneg_right hv' hd'
    rcases le_total (j+1) t with ht|ht
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
      refine (v.late h₂ hκ hC hB hb hD h hf hs hw hv l).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm'
        (pow_nonneg hb₀.le l)) hL₀.le).trans_eq ?_
      rw [pow_add]
      unfold L
      ring
    have h₁ : 1 ≤ (width m:ℝ) := one_le_two.trans hm.le
    have h₂' : ((width m:ℝ)^t)^3 ≤ volume m j := by
      rw [volume_eq]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h₁ ht) _
    have h₃ : b^(j+1) ≤ b^t := pow_le_pow_of_le_one hb₀.le hb'.le ht
    refine (early x hp hx t).2.trans ?_
    refine ((mul_le_mul_of_nonneg_right h₂' hd').trans hm').trans ?_
    calc
      _ ≤ P*b^t*((n:ℝ)+1)^a*D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₃ hP) (by positivity)) hd'
      _ ≤ L*(P*b^t*((n:ℝ)+1)^a*D) := le_mul_of_one_le_left (by positivity) hL
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (by positivity)) hd'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
