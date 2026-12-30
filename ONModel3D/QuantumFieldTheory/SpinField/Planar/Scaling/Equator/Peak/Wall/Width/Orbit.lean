module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Vector
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! A probe priced on every small wall determines one coherent family
of radial vectors. Its cost at any fixed wall bounds the vector at the
corresponding exterior radius, even for a different choice of wall. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Set Stress.Fixed
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor factor_pos)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (System radius_limit)
open Thermal.Dose.Transport.Physical (radial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} [CompleteSpace P.E]
    {C : Frame P (u : Filter ι)} {S : Thermal.Exclusion.Delete.Exterior.Motion P}
    {N : ι → ℕ} {k : ℕ} {X : ι → Observable} {A : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E → H} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

/-- Compatibility at every pair of positive physical radii. -/
def Coherent (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (x : ℝ → H) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → x t = radial J l p (s/t) (x s)

/-- Simultaneous radial vectors for all wall prices of a shrinking probe. -/
theorem Evolution.orbit (he : Evolution C S N j J l p) (hs : System C S N k A)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hx : ∀ b ∈ Ioc (0:ℝ) (1/4), ∃ U > (0:ℝ), Priced ↑u (fun i => ⌊b*N i⌋₊) X U) :
    ∃ x : ℝ → H, Coherent J l p x ∧
      (∀ t > 0, Reading C N j X t (output J l p t (x t))) ∧
      ∀ b > (0:ℝ), ∀ U > (0:ℝ), Priced ↑u (fun i => ⌊b*N i⌋₊) X U →
        ‖x (factor k*b)‖ ≤ A*U := by
  have small (t : ℝ) (ht' : 0 < t) : ∃ b ∈ Ioc (0:ℝ) (1/4), factor k*b ≤ t := by
    have hf := factor_pos k
    refine ⟨min (t/factor k) (1/4),⟨lt_min (div_pos ht' hf) (by norm_num),min_le_right _ _⟩,?_⟩
    rw [mul_comm,← le_div_iff₀ hf]
    exact min_le_left _ _
  have exists_at (t : ℝ) (ht' : 0 < t) : ∃ y, Reading C N j X t (output J l p t y) := by
    obtain ⟨b,hb,hbt⟩ := small t ht'
    obtain ⟨U,hU,hx'⟩ := hx b hb
    obtain ⟨v,_,hv⟩ := he.vector hs ht hn hb.1 (radius_limit hn hb.1) hU hx'
    exact ⟨_,hv t hbt⟩
  choose! x hread using exists_at
  refine ⟨x,?_,hread,?_⟩
  · intro s t h₀ hst
    obtain ⟨b,hb,hbs⟩ := small s h₀
    obtain ⟨_,_,hprice⟩ := hx b hb
    have hb' : b < s := (lt_mul_of_one_lt_left hb.1
      (lt_trans (by norm_num : (1:ℝ) < 8) hs.separated)).trans_le hbs
    have hv := (hread s h₀).later he hn (radius_limit hn hb.1) hprice hb' h₀ hst
    rw [output_propagate he.heats h₀ hst] at hv
    have ht' := h₀.trans_le hst
    exact output_injective he.heats t ((hread t ht').unique hv hn ht')
  · intro b hb U hu hprice
    obtain ⟨v,hv,hv'⟩ := he.vector hs ht hn hb (radius_limit hn hb) hu hprice
    have ht' := mul_pos (factor_pos k) hb
    have hy := hv' _ le_rfl
    rw [div_self ht'.ne',he.heats.radial_one] at hy
    rwa [output_injective he.heats _ ((hread _ ht').unique hy hn ht')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
