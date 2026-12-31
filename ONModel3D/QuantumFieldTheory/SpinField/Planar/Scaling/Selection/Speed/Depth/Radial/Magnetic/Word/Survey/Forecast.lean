module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product

/-! Bounds for an arbitrary subset of the forecasts. The number of
records need never be counted. Only the number of legs is fixed. -/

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

include hr ha hk hV hd hf

theorem one_record (l : ∀ i, Index (w i)) :
    Moments N Wt (fun i o => testNorm M 1 (Fc i o (l i))) := by
  let P i := singleDraw v.K (Y i) (w i) (l i)
  let U := fun i z x => P i z x * marker v.K (Y i) f (w i) (l i) x
  have hu (i) z x : |U i z x| ≤ D * P i z x := by
    have hp := (single_channel v.K (Y i) (w i) (l i)).nonneg z x
    dsimp only [U,P]
    rw [abs_mul,abs_of_nonneg hp,mul_comm D]
    exact mul_le_mul_of_nonneg_left (hf _ _) hp
  have h := Density.prediction hr ha hk hV (fun i => single_channel v.K (Y i) (w i) (l i))
    (fun i => single_positive (Y i) (w i) v (l i)) (zero_lt_one.trans_le hd) hu
  intro p
  refine (h p).mono fun i => ?_
  let g := fun z => |testNorm M 1 ((ρ (scalar (Seed.source a) (P i z)))⁻¹ *
    ρ (scalar (Seed.source a) (U i z)))|^p
  exact (single_mass v.K (Y i) (w i) v.q (l i) g).le

include hl in
theorem forecasts (u : ∀ i, Finset (Index (w i))) :
    Moments N Wt (fun i o => testNorm M 1
      (forecast v.K (Y i) f (w i) ρ (Seed.source a) (u i) o)) := by
  let e := fun i => finCongr (hl i).symm
  let T := fun i o j => testNorm M 1 (Fc i o j)
  have hw := fun i o => (joint_positive (Y i) (w i) v o).le
  have h₁ := fun i => (channel v.K (Y i) (w i)).total_mass v.q
  have h : Moments N Wt (fun i o => ∑ j : Fin q, T i o (e i j)) :=
    Moments.sum hw h₁ fun j _ => one_record hr ha hk hV hd hf (fun i => e i j)
  refine (((Moments.constant h₁ 1).plus hw h).pow q).mono hw fun i o => ?_
  rw [abs_of_nonneg (apply_nonneg ..),(e i).sum_comp (T i o)]
  let B := 1 + ∑ j, T i o j
  have h₀ (j) : 0 ≤ T i o j := apply_nonneg ..
  have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun j _ => h₀ j)
  have hn (j) (_ : j ∈ u i) : T i o j ≤ B :=
    (single_le_sum (f := T i o) (fun k _ => h₀ k) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hc : (u i).card ≤ q := (card_le_univ _).trans (by simp [Index,hl i])
  refine (WordJet.prod_le (WordJet.test_one M 1).le (u i)
    (Fc i o) (B := fun _ => B) hn).trans ?_
  rw [prod_const]
  exact (pow_le_pow_right₀ hB hc).trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
