module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Atlas.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the clearance of the actual annulus for a uniform comparison charge at all smaller spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas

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
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

open Refined.Congruence (Catalog straight list)
open Refined.Section (charge)
variable {n : ℕ} {R : ℝ} {K : Finset (ℂ × ℝ)}
variable [TopologicalSpace.SeparableSpace H]

theorem sweep (m : Seamless M) (hΩ : ‖Ω‖ = 1)
    (d : Read.Dyadic.Detects M Ω) (n : ℕ) (hR : 12 ≤ R) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (T : Set ℂ) (B : VonNeumannAlgebra H),
      T.Nonempty → Local.Room M T B a → ∀ r : ℝ, 1 ≤ r →
      ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp r → ‖Y Ω‖ = 1 →
      ∀ N S L, Dyadic.Small n a R N S L → N ∪ S ∪ L ⊆ closure T →
        |charge M (Y Ω) Ω N S L| ≤ 2/a*r^31 := by
  obtain ⟨A,hA,hg⟩ := Piece.growth m d n hR
  filter_upwards [self_mem_nhdsWithin,(Decay.arm one_pos A).eventually_le_const zero_lt_one,hg]
    with a ha hh h₁ T B he h r hr Y hy hn hx N S L g hT
  change 0 < a at ha
  have hm : ∃ p ∈ closure T, ∀ z ∈ N ∪ S ∪ L, dist z p ≤ 40*a := by
    rcases (N ∪ S ∪ L).eq_empty_or_nonempty with he' | ⟨p,hm⟩
    · exact ⟨_,subset_closure he.choose_spec,by simp [he']⟩
    exact ⟨p,hT hm,fun z hz => g.size z hz p hm⟩
  obtain ⟨p,hp,h₂⟩ := hm
  refine (Survey.small m hΩ ha hA g h₂ (h₁ _ _ _ g _ h₂) (h.around p hp) hr hy hn hx).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hr) _))
  rw [le_div_iff₀ ha,mul_assoc]
  rw [Real.rpow_one] at hh
  exact mul_le_of_le_one_right zero_le_two hh

theorem rate (m : Seamless M) (hΩ : ‖Ω‖ = 1) (h : Read.Dyadic.Detects M Ω)
    (hk : u ∈ Ioo (1:ℝ) 2) (ho : Dyadic.Original (envelope u) E K) (hR : 12 ≤ R) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (T : Set ℂ) (B : VonNeumannAlgebra H),
      T.Nonempty → Local.Room M T B a → ∀ d ∈ Icc a (2*a),
      Catalog a R (list K straight a d) → ∀ r : ℝ, 1 ≤ r →
      ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp r → ‖Y Ω‖ = 1 →
      Rate M (Y Ω) Ω (envelope u) E T a d (2/a*r^31) := by
  filter_upwards [sweep m hΩ h (3*(K.card+12)) hR]
    with a ha T B he hm d hd hg r hr Y hy hn hx N S L hc
  exact ha T B he hm r hr Y hy hn hx N S L (small hk ho hd hg hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas
end
