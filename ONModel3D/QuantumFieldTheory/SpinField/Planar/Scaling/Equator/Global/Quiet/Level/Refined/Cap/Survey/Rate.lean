module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every sufficiently fine change of mesh has a logarithmic preparation bound on the entire enclosing disk. -/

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

omit [TopologicalSpace.SeparableSpace H] in
theorem small (m : Seamless M) (hΩ : ‖Ω‖ = 1) (hs : 0 < s) (hA : 0 ≤ A)
    (g : Dyadic.Small n s R N S L) (hp : ∀ z ∈ N ∪ S ∪ L, dist z p ≤ 40*s)
    (hh : Growth (M (ball p (100*s))) Ω (M N) (M L) (M S) (Piece.amount A s) 30)
    (hi : M (ball p (100*s)) ≤ B) (hr : 1 ≤ r)
    (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp r) (hx : ‖Y Ω‖ = 1) :
    |charge M (Y Ω) Ω N S L| ≤ 2*(Piece.amount A s+8)*r^31 := by
  obtain ⟨_,hw,he⟩ := Piece.relation m g hp hs hx hΩ
  have hb := hh.polynomial hΩ (by unfold Piece.amount; positivity) hw
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have hl := hb r hr Y (anti hi hy) hn hx
  have hu := hb r hr 1 (one_mem _) (by rw [CStarRing.norm_one]; exact Real.one_le_exp (zero_le_one.trans hr)) hΩ
  rw [one_apply_eq_self] at hu
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add hl hu).trans_eq (by ring))

theorem sweep (m : Seamless M) (hΩ : ‖Ω‖ = 1) (h : Window.Room M T B)
    (he : T.Nonempty) (d : Read.Dyadic.Detects M Ω) (n : ℕ) (hR : 12 ≤ R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r : ℝ, 1 ≤ r →
      ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp r → ‖Y Ω‖ = 1 →
      ∀ N S L, Dyadic.Small n s R N S L → N ∪ S ∪ L ⊆ closure T →
        |charge M (Y Ω) Ω N S L| ≤ 2/s*r^31 := by
  obtain ⟨l,hw,hl⟩ := (h.balls.and self_mem_nhdsWithin).exists
  change 0 < l at hl
  obtain ⟨A,hA,hg⟩ := Piece.growth m d n hR
  filter_upwards [self_mem_nhdsWithin,(Decay.arm one_pos A).eventually_le_const zero_lt_one,hg,
    (eventually_lt_nhds (show 0 < l/100 by positivity)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with s hs hh h₁ hs' r hr Y hy hn hx N S L g hT
  change 0 < s at hs
  have hm : ∃ p ∈ closure T, ∀ z ∈ N ∪ S ∪ L, dist z p ≤ 40*s := by
    rcases (N ∪ S ∪ L).eq_empty_or_nonempty with he' | ⟨p,hm⟩
    · exact ⟨_,subset_closure he.choose_spec,by simp [he']⟩
    exact ⟨p,hT hm,fun z hz => g.size z hz p hm⟩
  obtain ⟨p,hp,h₂⟩ := hm
  have hi := (m.planar.isotone (ball_subset_ball (x := p)
    (by linarith only [hs'] : 100*s ≤ l))).trans (hw p hp)
  refine (small m hΩ hs hA g h₂ (h₁ _ _ _ g _ h₂) hi hr hy hn hx).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hr) _))
  rw [le_div_iff₀ hs,mul_assoc]
  rw [Real.rpow_one] at hh
  exact mul_le_of_le_one_right zero_le_two hh

def estimate (s r : ℝ) := 2/s*r^31

theorem rate (m : Seamless M) (hΩ : ‖Ω‖ = 1) (h : Window.Room M T B)
    (he : T.Nonempty) (hd : Read.Dyadic.Detects M Ω) (ht : 0 < t)
    (hk : u ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u t E) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 1 ≤ r → ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp r → ‖Y Ω‖ = 1 →
      Rate M (Y Ω) Ω (envelope u) E T (step t n) (step t (n+1)) (estimate (step t (n+1)) r) := by
  obtain ⟨J,hJ,hj⟩ := ha
  obtain ⟨R,hR,hr⟩ := Dyadic.bounded J
  have hv := sweep m hΩ h he hd (J.card+36) hR
  have hu := (Dyadic.tends ht).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hj,hu.eventually hv,hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with n hn hh hu' r hl Y hy hY hx
  rw [show step t n = 2*step t (n+1) by rw [Dyadic.half]; ring]
  exact fun _ _ _ hcut => hh _ hl _ hy hY hx _ _ _ (Dyadic.small hJ hk hn
    (Dyadic.pos ht _) (le_of_lt hu') hR hr hcut)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
