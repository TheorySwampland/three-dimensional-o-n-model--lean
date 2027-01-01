module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Paying once for the first mesh and then summing the successive variation bounds keeps the degree fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s

local notation "E₁" => ball c b
local notation "T₁" => ring c i o

open Refined.Dyadic (step)
open Refined.Section (charge)
open Refined.Boundary (multiplier multiplier_pos)
variable {N S L : Set ℂ} {p : ℂ} {A R r : ℝ} {n : ℕ} {Y : H →L[ℂ] H}
variable [TopologicalSpace.SeparableSpace H]

theorem growth (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (j : Pair W u c b δ i o) (ht : 0 < t) (ha : Select.Aligned u t E₁)
    (h : Window.Room W T₁ B) (hi : W (envelope u) ≤ B) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ n in atTop, ∃ F, Face G y s u c b δ i o (step t n) B F ∧
      Fast.Test B G.vacuum F (P^n) 31 := by
  have hd := (Read.Dyadic.detects m.net m.circles hr).placed m.scale
  have hg := rate (m.net.placed m.scale) hΩ h (Gap.nonempty j) hd ht j.target.ratio ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop 1).and (faces m hΩ hy ho j ht h)).and hg)
  obtain ⟨C,hC,hl⟩ := Refinement.length_exists (Circles.ball c j.target.positive)
  obtain ⟨F,hf⟩ := (hN _ le_rfl).1.2
  obtain ⟨D,hD,hf'⟩ := hf.test m hr hi
  let K := C*multiplier 40 40*8/t^2
  have hK : 0 ≤ K := by have := multiplier_pos 40 40; unfold K; positivity
  let V := 1+K+D
  have hV : 1 ≤ V := by unfold V; linarith only [hK,hD]
  have hV' := zero_lt_one.trans_le hV
  have hb (n : ℕ) (hn : N ≤ n) :
      ∃ F, Face G y s u c b δ i o (step t n) B F ∧ Fast.Test B G.vacuum F (V*4^n) 31 := by
    induction n,hn using Nat.le_induction with
    | base =>
      refine ⟨F,hf,hf'.affine,?_,hf'.stable⟩
      intro r hr Y hY hn hx
      refine (hf'.bound r hr Y hY hn hx).trans (mul_le_mul_of_nonneg_right ?_
        (pow_nonneg (zero_le_one.trans hr) _))
      exact (show D ≤ V by unfold V; linarith only [hK]).trans
        (le_mul_of_one_le_right hV'.le (one_le_pow₀ (by norm_num)))
    | succ n hn ih =>
      obtain ⟨L,hL,hL'⟩ := ih
      obtain ⟨J,hJ⟩ := (hN _ (Nat.le_succ_of_le hn)).1.2
      obtain ⟨_,_,hh⟩ := hJ.test m hr hi
      refine ⟨J,hJ,hh.affine,?_,hh.stable⟩
      intro r hr Y hY hn' hx
      have ha' := adjacent m hd ht hl hL hJ hr hY hx ((hN n hn).2 r hr Y hY hn' hx)
      have hm : K*4^n*r^31 ≤ V*4^n*r^31 := by
        have hk : K ≤ V := by unfold V; linarith only [hD]
        gcongr
      have hp := hL'.bound r hr Y hY hn' hx
      have h₁ : 0 ≤ V*4^n*r^31 := by positivity
      have h₂ := (abs_sub_abs_le_abs_sub (J (Y G.vacuum)) (L (Y G.vacuum))).trans
        ((abs_sub_comm ..).trans_le (ha'.trans hm))
      rw [pow_succ]
      linarith only [hp,h₁,h₂]
  refine ⟨V*4,by linarith only [hV],?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨L,hL,hL'⟩ := hb n hn
  refine ⟨L,hL,hL'.affine,?_,hL'.stable⟩
  intro r hr Y hy hn' hx
  refine (hL'.bound r hr Y hy hn' hx).trans ?_
  have hh : V ≤ V^n := by simpa using pow_le_pow_right₀ hV (hN n hn).1.1
  rw [mul_pow]
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
