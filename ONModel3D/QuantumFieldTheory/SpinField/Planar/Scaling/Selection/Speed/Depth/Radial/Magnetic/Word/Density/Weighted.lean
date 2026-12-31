module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Series
import Mathlib.Tactic.Positivity

/-! Transfer the moment estimate to bounded signed payoffs, using
unmodified record masses as the denominators. This keeps the channel
fixed in both the joint and marked readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal


open Critical Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction)
open Profile (Realizes scalar)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}
variable {Ω : Type} [Fintype Ω] {S : Finset Site} {Y Z : Ω → (↥S → A) → ℝ}

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem absolute_test (h : ∀ o x, |Z o x| ≤ Y o x) (f : Ω → ℝ) (q : Letters A) :
    ∑ x, entries q S x * |test Z f x| ≤ ∑ o, mass Y q o * |f o| := by
  simp only [mass,sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun o x => entries q S x * Y o x * |f o|)]
  refine sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..)
    (show 0 ≤ entries q S x from measureReal_nonneg)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h o x) (abs_nonneg _)) measureReal_nonneg

omit [Fintype A] [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A] in
theorem absolute_bound (h : ChannelBound Y) (hz : ∀ o x, |Z o x| ≤ Y o x)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : ↥S → A) : |test Z f x| ≤ 1 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun o _ => ?_).trans (h.total x).le)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf o)).trans (hz o x)

theorem ChannelBound.weighted (h : ChannelBound Y) (hz : ∀ o x, |Z o x| ≤ Y o x)
    (hr : Realizes ρ φ) {n k d : ℕ} {B C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ o, 0 < mass Y v.q o)
    (ht : ∀ t, ∀ f : (↥S → A) → ℝ, (∀ x, |f x| ≤ 1) →
      stageWeight k t * |PowerSeries.coeff n (ρ (scalar (Seed.source a) f))| ≤
        C * (stageWeight (k+d) t * ∑ x, entries v.q S x * |f x|) + B) :
    Estimate (mass Y v.q)
      (fun o => PowerSeries.coeff n (ρ (scalar (Seed.source a) (Z o))) / mass Y v.q o)
      k d C B := by
  intro t f hf
  simp only [mul_div_cancel₀ _ (hm _).ne']
  have hh := ht t _ (absolute_bound h hz f hf)
  rw [sample Z hr] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (absolute_test hz f v.q) (weight_nonneg ..)) hc) le_rfl)

variable {I : Type*} {N : I → ℕ} {X : I → Type} [∀ i, Fintype (X i)]
  {V : I → Finset Site} {P U : ∀ i, X i → (↥(V i) → A) → ℝ}

def value (q : Letters A) (ρ : MvPowerSeries (Fin r) ℝ →+* Direction)
    (p : Letter.Pattern A → MvPowerSeries (Fin r) ℝ)
    (Y Z : Ω → (↥S → A) → ℝ) (o : Ω) :=
  PowerSeries.C (mass Y q o)⁻¹ * ρ (scalar p (Z o))

theorem weighted (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (hV : ∀ i, V i ⊆ box (N i)) (hP : ∀ i, ChannelBound (P i))
    (hm : ∀ i o, 0 < mass (P i) v.q o) (hu : ∀ i o x, |U i o x| ≤ P i o x) :
    Moments N (fun i => mass (P i) v.q)
      (fun i o => WordJet.testNorm M 1 (value v.q ρ (Seed.source a) (P i) (U i) o)) := by
  refine Moments.series (fun i o => (hm i o).le) (fun i => (hP i).total_mass _) ?_
  intro k hₖ p
  obtain ⟨L,hL,he⟩ := arc hr ha hk k hₖ
  obtain ⟨d,hd⟩ := probe hL
  obtain ⟨C,hC,B,hB,D,h⟩ := hd (order d p)
  have hs : 0 ≤ series := tsum_nonneg fun _ => by positivity
  have h₀ : 0 ≤ cost C d p := by unfold cost; positivity
  refine ⟨(C+1)^p + cost C d p * B * series,by positivity,D,fun i => ?_⟩
  have ht := h _ _ (hV i)
  simp_rw [← he (V i)] at ht
  simp only [value,PowerSeries.coeff_C_mul,inv_mul_eq_div]
  refine (all_moments ((hP i).weighted (hu i) hr hC (hm i) ht) (fun o => (hm i o).le)
    ((hP i).total_mass v.q) hC (mul_nonneg hB (weight_nonneg ..))).trans ?_
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) (weight_one ..)) ?_
  exact le_of_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
