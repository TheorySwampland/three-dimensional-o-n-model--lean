module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Rows

/-! Pass from signed coefficients to the full truncated norm,
including the normalization of one marginal and the pullback
along the label map of the selected leg. -/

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

variable {Ω : Type} [Fintype Ω]
    {P U : Ω → (↥S → A) → ℝ} {R : ℝ} {p : ℕ}

theorem jet_sum (E : Ω → Direction) {B t : ℝ}
    (h : ∀ k ≤ M, t * ∑ o, |coeff k (E o)| ≤ B) :
    t * ∑ o, testNorm M 1 (E o) ≤ ((M:ℝ)+1) * B := by
  simp only [WordJet.testNorm,WordJet.radius_eq,WordJet.realNorm_eq,abs_one,one_pow,mul_one]
  rw [sum_comm,mul_sum]
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    sum_le_sum (s := range (M+1)) (fun k hk => h k (Nat.le_of_lt_succ (mem_range.mp hk)))

def difference (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (ρ : MvPowerSeries (Fin r) ℝ →+* Direction) (h : S ⊆ box (2*D))
    (P U : Ω → (↥S → A) → ℝ) (o : Ω) :=
  value v.q ρ (Seed.source a) P U o - C (mass P v.q o)⁻¹ * measure a ρ h (U o)

include hr in
theorem change_sum (H : AccurateAt a ρ M p D)
    (h : S ⊆ box (2*D)) (hP : ChannelBound P) (hR : 0 < R)
    (hm : ∀ o, 0 < mass P v.q o) (hU : ∀ o x, |U o x| ≤ R * P o x) :
    stageWeight p D * ∑ o, mass P v.q o * testNorm M 1 (difference a ρ h P U o) ≤
      ((M:ℝ)+1) * R := by
  refine le_trans (le_of_eq (congrArg (stageWeight p D * ·) (sum_congr rfl fun o _ => ?_)))
    (jet_sum (M := M) (fun o => read ρ (Seed.source a) S (U o) - measure a ρ h (U o))
      fun k hₖ => coefficient_sum hr H k hₖ h hP hR hU)
  rw [difference,Density.value,← mul_sub,WordJet.test_scale,abs_of_pos (inv_pos.mpr (hm o)),
    mul_inv_cancel_left₀ (hm o).ne']
  rfl

variable (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark) (i : Index w)

include hr in
theorem single_change (H : AccurateAt a ρ M p D)
    (h : sites v.K Y w ⊆ box (2*D)) (hR : 0 < R)
    (U : Output Y w A i → (↥(sites v.K Y w) → A) → ℝ)
    (hU : ∀ z x, |U z x| ≤ R * singleDraw v.K Y w i z x) :
    stageWeight p D * ∑ o, mass (joint v.K Y w) v.q o *
      testNorm M 1 (difference a ρ h (singleDraw v.K Y w i) U (o i)) ≤ ((M:ℝ)+1) * R := by
  rw [single_mass v.K Y w v.q i (fun z =>
    testNorm M 1 (difference a ρ h (singleDraw v.K Y w i) U z))]
  exact change_sum hr H h (single_channel ..) hR (single_positive Y w v i) hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
