module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Deviation

/-! Control all exact row moments under the joint zeroth order
law. The one-output rows use the same density theorem before
pulling back to the full record. -/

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

variable (u : ∀ i, Finset (Index (w i))) (l : ∀ i, Index (w i))
local notation "Row" => fun i => four v.K (Y i) f (w i) (u i) (l i) v.q
  (read ρ (Seed.source a) (sites v.K (Y i) (w i)))

include hr ha in
theorem residual_norm (i : I) (o : Record (Y i) (w i) A) :
    testNorm M 1 ((Row i o).residual) =
      (Wt i o)⁻¹ * testNorm M 1 (error v.K (Y i) f (w i) ρ (Seed.source a) (u i) (l i) o) := by
  rw [four_residual,WordJet.test_scale,abs_of_pos
    (inv_pos.mpr (joint_positive (Y i) (w i) v o))]
  · rw [read,← PowerSeries.coeff_zero_eq_constantCoeff_apply,hr.initial ha]
    exact (positive a (margin_pos v.K (Y i) (w i) o (l i))).ne'
  exact (single_positive (Y i) (w i) v (l i) _).ne'

include hr ha hk hV hd hf in
theorem single_rows :
    Moments N Wt (fun i o => testNorm M 1 (Row i o).a) ∧
    Moments N Wt (fun i o => testNorm M 1 (Row i o).z) ∧
    Moments N Wt (fun i o => testNorm M 1 (Row i o).z⁻¹) := by
  let P i := singleDraw v.K (Y i) (w i) (l i)
  let U := fun i z x => P i z x * marker v.K (Y i) f (w i) (l i) x
  have hc := fun i => single_channel v.K (Y i) (w i) (l i)
  have hp := fun i => single_positive (Y i) (w i) v (l i)
  have hu (i) z x : |U i z x| ≤ D * P i z x := by
    dsimp only [U,P]
    rw [abs_mul,abs_of_nonneg ((hc i).nonneg z x),mul_comm D]
    exact mul_le_mul_of_nonneg_left (hf _ _) ((hc i).nonneg z x)
  have h₁ := Density.scaled (P := P) (U := U) hr ha hk hV hc hp (zero_lt_one.trans_le hd) hu
  have h₂ := Density.weighted (P := P) (U := P) hr ha hk hV hc hp
    (fun i z x => (abs_of_nonneg ((hc i).nonneg z x)).le)
  have h₃ := h₂.inverse (fun i z => (hp i z).le) (fun i => (hc i).total_mass v.q)
    (fun i z => Density.initial (P := P) hr ha i z (hp i z))
  have pull (g : ∀ i, Output (Y i) (w i) A (l i) → ℝ)
      (h : Moments N (fun i => mass (P i) v.q) g) :
      Moments N Wt (fun i o => g i (o (l i))) := by
    intro p
    exact (h p).mono fun i =>
      (single_mass v.K (Y i) (w i) v.q (l i) (fun z => |g i z|^p)).le
  let V := fun i => value v.q ρ (Seed.source a) (P i) (P i)
  have ha' := pull (fun i z => testNorm M 1 (value v.q ρ (Seed.source a) (P i) (U i) z)) h₁
  have hz := pull (fun i z => testNorm M 1 (V i z)) h₂
  have hi := pull (fun i z => testNorm M 1 (V i z)⁻¹) h₃
  exact ⟨ha',hz,hi⟩

include hr ha hk hV hl hd hf in
theorem row_cost : Moments N Wt (fun i o => (Row i o).cost (testNorm M 1)) := by
  let P := fun i => outside v.K (Y i) f (w i) (insert (l i) (u i))
  let Z := fun i o x => marker v.K (Y i) f (w i) (l i) x * P i o x
  have hp (i) o x : |P i o x| ≤ D^q * joint v.K (Y i) (w i) o x :=
    outside_le hl hd hf i (insert (l i) (u i)) o x
  have hz (i) o x : |Z i o x| ≤ (D * D^q) * joint v.K (Y i) (w i) o x := by
    dsimp only [Z]
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hf _ _) (hp i o x) (abs_nonneg _) (zero_le_one.trans hd)
  have hc := fun i => channel v.K (Y i) (w i)
  have hm := fun i => joint_positive (Y i) (w i) v
  have hw := fun i o => (hm i o).le
  have h₀ := zero_lt_one.trans_le hd
  have h₁ := Density.scaled hr ha hk hV hc hm (pow_pos h₀ q) hp
  have h₂ := Density.scaled hr ha hk hV hc hm (mul_pos h₀ (pow_pos h₀ q)) hz
  have h₃ := Moments.constant (N := N) (fun i => (hc i).total_mass v.q) 1
  obtain ⟨ha₁,hz₁,hz₂⟩ := single_rows hr ha hk hV hd hf u l
  have he : Moments N Wt (fun i o => testNorm M 1 (Row i o).residual) := by
    simp_rw [residual_norm hr ha u l]
    exact deviation hr ha hk hV hl hd hf u l
  exact (((((h₃.plus hw ha₁).plus hw h₁).plus hw hz₁).plus hw h₂).plus hw hz₂).plus hw he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
