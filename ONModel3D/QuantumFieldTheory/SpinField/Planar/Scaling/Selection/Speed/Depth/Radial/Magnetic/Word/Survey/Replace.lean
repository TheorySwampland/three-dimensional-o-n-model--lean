module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Deviation

/-! In total variation the four replacements have a cost
independent of both the alphabet and the length of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Finset
open Critical Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open PowerSeries Filter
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

    {M : ℕ} {D : ℕ} {S : Finset Site}
open Density (ChannelBound test)
open Meet.Reading (project)
open Meet.Reading.Orbit renaming weight → stageWeight
open Exterior (multiplier)
variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, coeff j (φ (complexSeries _ (a.drift i))) = 0)

variable {p : ℕ} (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark)
    (u : Finset (Index w)) (i : Index w)
    {f : Fin 2 → A → ℝ} {R : ℝ}
    (h : sites v.K Y w ⊆ box (2*D))

local notation "V" => sites v.K Y w
local notation "W" => mass (joint v.K Y w) v.q
local notation "X" => four v.K Y f w u i v.q (read ρ (Seed.source a) V)
local notation "Z" => four v.K Y f w u i v.q (measure a ρ h)

def amount (M q : ℕ) (R : ℝ) :=
  (((M:ℝ)+1) * R + ((M:ℝ)+1) * R^q) + (((M:ℝ)+1) * 1 + ((M:ℝ)+1) * (R * R^q))

include hr in
theorem replacements (H : AccurateAt a ρ M p D) (hR : 1 ≤ R)
    (hf : ∀ c x, |f c x| ≤ R) (hw : w.length = q) :
    stageWeight p D * ∑ o, W o * Four.changeSize (testNorm M 1) (X o) (Z o)
      ≤ amount M q R := by
  let P := outside v.K Y f w (insert i u)
  let B := fun o x => marker v.K Y f w i x * P o x
  let U := fun z x => singleDraw v.K Y w i z x * marker v.K Y f w i x
  have hu (z) x : |U z x| ≤ R * singleDraw v.K Y w i z x := by
    have hh := (single_channel v.K Y w i).nonneg z x
    dsimp only [U]
    rw [abs_mul,abs_of_nonneg hh,mul_comm R]
    exact mul_le_mul_of_nonneg_left (hf _ _) hh
  have hp (o) x : |P o x| ≤ R^q * joint v.K Y w o x :=
    outside_le (v := v) (w := fun _ : Unit => w) (Y := fun _ => Y)
      (fun _ => hw) hR hf () (insert i u) o x
  have hb (o) x : |B o x| ≤ R * R^q * joint v.K Y w o x := by
    dsimp only [B]
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hf _ _) (hp o x) (abs_nonneg _) (zero_le_one.trans hR)
  have hc := channel v.K Y w
  have hm := joint_positive Y w v
  have h₀ := zero_lt_one.trans_le hR
  have h₁ := single_change hr Y w i H h h₀ U hu
  have h₂ := change_sum hr H h hc (pow_pos h₀ q) hm hp
  have h₃ := single_change hr Y w i H h zero_lt_one (singleDraw v.K Y w i)
    (fun z x => by rw [abs_of_nonneg ((single_channel v.K Y w i).nonneg z x),one_mul])
  have h₄ := change_sum hr H h hc (mul_pos h₀ (pow_pos h₀ q)) hm hb
  simp only [Four.changeSize,mul_add,sum_add_distrib]
  exact add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
