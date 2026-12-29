module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Plateau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control every fixed refinement of the packing by the same constant
along a flat moving-temperature sequence. The free box is sent to
infinity separately at each index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Length
open Newton.Contact (Roots)
open Scaling.Record.Contact (Annulus crossing mean)
open scoped ENNReal

variable {D K c A d : ℝ} {L : ℕ} {V : Annulus} {β : ℝ} {i j : ℕ}

open Scaling.Record.Contact (count grid factor Leg)
variable {b : ℕ → ℝ} {u : ℕ → ℕ} {H : ℝ}

def cost (b : Band) (j : ℕ) {N : ℕ} (f : Leg N → Leg N → ℕ) :=
  mean (in_band b.property).1.le j f / (g b j)^2

theorem cost_nonneg (b : Band) (j : ℕ) {N : ℕ} (f : Leg N → Leg N → ℕ) :
    0 ≤ cost b j f := div_nonneg (Record.Contact.mean_nonneg ..) (sq_nonneg _)

def score (b : Band) (V : Annulus) (j k N : ℕ) :=
  cost b j (count (N := N) V.C V.a V.A j (2^(j-k)))

theorem packing (h : Meeting D) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (h₁ : h.a = V.a) (h₂ : h.A = V.A) (hA : 0 ≤ A) (ha : Nearby D (h.L+4) A)
    (hK : h.K*A ≤ K) (hK' : h.K^2*A ≤ K)
    (hij : i+h.L ≤ j) (hi : i+V.L ≤ j) (hw : (2:ℝ)^j * m β ≤ D) :
    ∀ᶠ N in atTop, cost ⟨β,hb⟩ j (count (N := N) V.C V.a V.A j (2^i)) * weight β i ≤
      factor V K * weight β j := by
  have he : i ≤ j := by omega
  have hβ := (in_band hb).1
  have hg : 0 < g β j := free_axial_pos hβ _
  filter_upwards [visit h hb hA ha hK hK' hij hw] with N hv
  have hh (z : Site) :
      meanHit hβ.le V.a V.A N (h.B*2^i) j z ^ 2 * leg β i^2 ≤ (K*(g β j * leg β j))^2 := by
    rw [← h₁,← h₂]
    apply meanHit_bound _ (sq_nonneg _) (sq_nonneg _)
    intro e hmem
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hit_nonneg _) (leg_pos hβ i).le) (hv z e hmem) _
  let f := count (N := N) V.C V.a V.A j (2^i)
  have hl : mean hβ.le j f * leg β i^2 ≤
      (3*((V.C:ℝ)+1))^3 * ((2:ℝ)^j/2^i)^3 * (K*(g β j * leg β j))^2 := by
    refine (mul_le_mul_of_nonneg_right (Record.Contact.count_mean hβ.le N V.C V.A he
      (V.small hi) (Nat.le_mul_of_pos_left _ h.radius)) (sq_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun z _ => hh z)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Record.Contact.grid_card V.C he) (sq_nonneg _)
  change mean hβ.le j f / (g β j)^2 * weight β i ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hg)]
  unfold weight factor
  rw [← mul_assoc,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by field_simp)

def row (h : Plateau b u H) (n : ℕ) : Band := ⟨b n,h.band n⟩

theorem Plateau.packing (hp : Plateau b u H) (h : Meeting D)
    (h₁ : h.a = V.a) (h₂ : h.A = V.A) (hD : 0 < D)
    (hA : 0 < A) (ha : Nearby D (h.L+4) A) :
    ∃ (L : ℕ) (P : ℝ), ∀ k ≥ L, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      score (row hp n) V (u n) k N ≤ P := by
  let T := max (h.K*A) (h.K^2*A)
  refine ⟨max h.L V.L,factor V T * H,fun k hk => ?_⟩
  filter_upwards [hp.large.eventually (eventually_ge_atTop k),hp.short.eventually_le_const hD,
    hp.flat k] with n hn hw ht
  have he := Aperture.packing (i := u n-k) (j := u n) h (hp.band n) h₁ h₂ hA.le ha
    (K := T) (le_max_left ..) (le_max_right ..) (by omega) (by omega) hw
  filter_upwards [he] with N he
  apply le_of_mul_le_mul_right _ (weight_pos (in_band (hp.band n)).1 (u n-k))
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left ht (by unfold factor; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
