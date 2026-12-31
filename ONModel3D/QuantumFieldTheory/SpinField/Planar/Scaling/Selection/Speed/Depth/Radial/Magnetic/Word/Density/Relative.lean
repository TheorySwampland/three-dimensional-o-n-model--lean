module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Moment
import Mathlib.Tactic.Positivity

/-! Every fixed moment of a real arc coefficient relative to its
physical record mass grows at most polynomially with the diameter of
the input box. Both signed payoff and record may use private randomness. -/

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

variable {Ω : Type} [Fintype Ω] {S : Finset Site} {Y : Ω → (↥S → A) → ℝ}

structure ChannelBound (Y : Ω → (↥S → A) → ℝ) : Prop where
  nonneg : ∀ o x, 0 ≤ Y o x
  total : ∀ x, ∑ o, Y o x = 1

omit [Nonempty A] in
theorem ChannelBound.total_mass (h : ChannelBound Y) (q : Letters A) :
    ∑ o, mass Y q o = 1 := by
  simp only [mass]
  rw [sum_comm]
  simp only [← mul_sum,h.total,mul_one]
  exact Meet.Reading.total q S

theorem ChannelBound.estimate (h : ChannelBound Y)
    (hr : Realizes ρ φ) {n k d : ℕ} {B C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ o, 0 < mass Y v.q o)
    (ht : ∀ t, ∀ f : (↥S → A) → ℝ, (∀ x, |f x| ≤ 1) →
      stageWeight k t * |PowerSeries.coeff n (ρ (scalar (Seed.source a) f))| ≤
        C * (stageWeight (k+d) t * ∑ x, entries v.q S x * |f x|) + B) :
    Estimate (mass Y v.q)
      (fun o => PowerSeries.coeff n (ρ (scalar (Seed.source a) (Y o))) / mass Y v.q o)
      k d C B := by
  intro t f hf
  simp only [mul_div_cancel₀ _ (hm _).ne']
  have hh := ht t _ (test_bound Y h.nonneg h.total f hf)
  rw [sample Y hr] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (test_mean Y v.q h.nonneg f) (weight_nonneg ..)) hc) le_rfl)

theorem relative (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (k : ℕ) (hₖ : k ≤ M) (p : ℕ) :
    ∃ E ≥ (0:ℝ), ∃ D : ℕ, ∀ n, ∀ S ⊆ box n, ∀ (Ω : Type) [Fintype Ω]
      (Y : Ω → (↥S → A) → ℝ), ChannelBound Y → (∀ o, 0 < mass Y v.q o) →
      ∑ o, mass Y v.q o *
        |PowerSeries.coeff k (ρ (scalar (Seed.source a) (Y o))) / mass Y v.q o|^p ≤
        E * stageWeight D n := by
  obtain ⟨L,hL,he⟩ := arc hr ha hk k hₖ
  obtain ⟨d,hd⟩ := probe hL
  obtain ⟨C,hC,B,hB,D,h⟩ := hd (order d p)
  have hs : 0 ≤ series := tsum_nonneg fun _ => by positivity
  have h₀ : 0 ≤ cost C d p := by unfold cost; positivity
  refine ⟨(C+1)^p + cost C d p * B * series,by positivity,D,fun n S hS Ω _ Y hy hm => ?_⟩
  have ht := h n S hS
  simp_rw [← he S] at ht
  refine (all_moments (hy.estimate hr hC hm ht) (fun o => (hm o).le)
    (hy.total_mass v.q) hC (mul_nonneg hB (weight_nonneg ..))).trans ?_
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) (weight_one ..)) ?_
  exact le_of_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
