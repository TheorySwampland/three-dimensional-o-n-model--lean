module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Uniform

/-! A single exterior density gives a uniform bound on the
signed coefficient difference for every subwindow and every
observation channel on that window. -/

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

section
variable (a ρ)

def measure (h : S ⊆ box (2*D)) :=
  weighted (entries v.q (box (4*D)))
    (project (h.trans (Cut.box_subset (by omega : 2*D ≤ 4*D)))) (multiplier a ρ D)

def AccurateAt (M p D : ℕ) :=
  ∀ k ≤ M, ∀ (S : Finset Site) (h : S ⊆ box (2*D)), ∀ f : (↥S → A) → ℝ,
    (∀ x, |f x| ≤ 1) →
      stageWeight p D * |coeff k (read ρ (Seed.source a) S f - measure a ρ h f)| ≤ 1

end

include hr ha hk in
theorem uniform (h : Exterior.Protect v) (p : ℕ) :
    ∀ᶠ D in atTop, AccurateAt a ρ M p D := by
  have he := (eventually_all_finset (Iic M)).mpr fun k hk' =>
    Exterior.uniform hr ha hk k (mem_Iic.mp hk') h p
  filter_upwards [he] with D hD k hₖ S hS f hf
  let x := Density.cylinder v.fixed f
  let g := f ∘ project hS
  have hi : scalar (Seed.source a) f = scalar (Seed.source a) g :=
    (Seed.marginal a f x (Meet.Terminal.evaluate_word v.q S f)).trans
      (Seed.marginal a g x (Meet.Terminal.evaluate_word v.q S f)).symm
  rw [map_sub,read,hi]
  exact hD k (mem_Iic.mpr hₖ) g fun _ => hf _

variable {Ω : Type} [Fintype Ω]
    {P U : Ω → (↥S → A) → ℝ} {R : ℝ} {p : ℕ}

theorem measure_test (h : S ⊆ box (2*D)) (k : ℕ) (f : Ω → ℝ) :
    coeff k (measure a ρ h (test U f)) =
      ∑ o, coeff k (measure a ρ h (U o)) * f o := by
  simp only [measure,weighted,test,map_sum,coeff_C_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun o _ => sum_congr rfl fun x _ => by ac_rfl

include hr in
theorem coefficient_sum (H : AccurateAt a ρ M p D) (k : ℕ) (hₖ : k ≤ M)
    (h : S ⊆ box (2*D)) (hP : ChannelBound P) (hR : 0 < R)
    (hU : ∀ o x, |U o x| ≤ R * P o x) :
    stageWeight p D * ∑ o, |coeff k (read ρ (Seed.source a) S (U o) -
      measure a ρ h (U o))| ≤ R := by
  let d := fun o => coeff k (read ρ (Seed.source a) S (U o) - measure a ρ h (U o))
  let f := fun o => polarity (d o) * R⁻¹
  have hf (x) : |test U f x| ≤ 1 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun o _ => ?_).trans (hP.total x).le)
    rw [abs_mul,show f o = polarity (d o) * R⁻¹ from rfl,abs_mul,abs_of_pos (inv_pos.mpr hR),← mul_assoc,
      mul_inv_le_iff₀ hR,mul_comm (P o x)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (polarity_le _)).trans (hU o x)
  have he := H k hₖ S h (test U f) hf
  rw [map_sub,read,Density.sample U hr,measure_test,← sum_sub_distrib] at he
  have hh : ∑ o, (coeff k (ρ (scalar (Seed.source a) (U o))) * f o -
      coeff k (measure a ρ h (U o)) * f o) = (∑ o, |d o|) * R⁻¹ := by
    rw [sum_mul]
    refine sum_congr rfl fun o _ => ?_
    rw [← sub_mul,← map_sub,← polarity_mul (d o)]
    change d o * (polarity (d o) * R⁻¹) = _
    ac_rfl
  rw [hh,abs_of_nonneg (by positivity),← mul_assoc,mul_inv_le_iff₀ hR,one_mul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
