module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Forecast

/-! The error per unit mass is a product and a difference of
normalized readouts on the same panel. This controls large forecasts
even on records of very small probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Finset
open Critical Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (complexSeries)
open WordJet (Direction testNorm)
open Profile (Realizes scalar)
open Density (mass Moments value)
open scoped Classical
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ} {I : Type*} {N : I → ℕ}
    {Y : I → Signal.Mark → ℕ × Finset Site} {w : I → List Signal.Mark}
    {f : Fin 2 → A → ℝ} {D : ℝ}

variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (hV : ∀ i, sites v.K (Y i) (w i) ⊆ box (N i)) (hl : ∀ i, (w i).length = q)
    (hd : 1 ≤ D) (hf : ∀ c x, |f c x| ≤ D)

local notation "Wt" => fun i => mass (joint v.K (Y i) (w i)) v.q
local notation "Fc" => fun i o => conditional v.K (Y i) f (w i) ρ (Seed.source a) o

include hl hd hf in
theorem outside_le (i : I) (u : Finset (Index (w i))) (o : Record (Y i) (w i) A)
    (x : ↥(sites v.K (Y i) (w i)) → A) :
    |outside v.K (Y i) f (w i) u o x| ≤ D^q * joint v.K (Y i) (w i) o x := by
  rw [outside,abs_mul,abs_of_pos (joint_pos ..),mul_comm (D^q),Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (joint_pos ..).le
  have hc : uᶜ.card ≤ q := (card_le_univ _).trans (by simp [Index,hl i])
  refine le_trans (b := ∏ _ ∈ uᶜ, D) (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _ _)) ?_
  rw [prod_const]
  exact pow_le_pow_right₀ hd hc

include hr ha hk hV hl hd hf

theorem deviation (u : ∀ i, Finset (Index (w i))) (l : ∀ i, Index (w i)) :
    Moments N Wt (fun i o => (Wt i o)⁻¹ * testNorm M 1
      (error v.K (Y i) f (w i) ρ (Seed.source a) (u i) (l i) o)) := by
  let J := fun i => joint v.K (Y i) (w i)
  let P := fun i => outside v.K (Y i) f (w i) (insert (l i) (u i))
  let Z := fun i o x => marker v.K (Y i) f (w i) (l i) x * P i o x
  have hp (i) o x : |P i o x| ≤ D^q * J i o x :=
    outside_le hl hd hf i (insert (l i) (u i)) o x
  have hz (i) o x : |Z i o x| ≤ (D * D^q) * J i o x := by
    dsimp only [Z]
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hf _ _) (hp i o x) (abs_nonneg _) (zero_le_one.trans hd)
  have hc := fun i => channel v.K (Y i) (w i)
  have hm := fun i => joint_positive (Y i) (w i) v
  have hw := fun i o => (hm i o).le
  have h₀ := zero_lt_one.trans_le hd
  have h₁ := Density.scaled hr ha hk hV hc hm (pow_pos h₀ q) hp
  have h₂ := Density.scaled hr ha hk hV hc hm (mul_pos h₀ (pow_pos h₀ q)) hz
  have h₃ := one_record hr ha hk hV hd hf l
  refine ((h₃.mul hw h₁).plus hw h₂).mono hw fun i o => ?_
  have h := hm i o
  change |(Wt i o)⁻¹ * testNorm M 1 (Fc i o (l i) * ρ (scalar (Seed.source a) (P i o)) -
    ρ (scalar (Seed.source a) (Z i o)))| ≤ _
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h.le) (apply_nonneg ..)),
    Density.value,Density.value,WordJet.test_scale,WordJet.test_scale,abs_of_pos (inv_pos.mpr h),
    mul_left_comm (testNorm M 1 _),← mul_add]
  refine le_trans ?_ (le_abs_self _)
  exact mul_le_mul_of_nonneg_left ((map_sub_le_add ..).trans
    (add_le_add (map_mul_le_mul ..) le_rfl)) (inv_nonneg.mpr h.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
