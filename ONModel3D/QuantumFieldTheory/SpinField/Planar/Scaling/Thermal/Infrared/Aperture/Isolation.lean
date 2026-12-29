module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A flat sequence pays a definite isolated crossing at some fixed
resolution. Repeated refinement would otherwise spend more than
the uniform bound on the expected packing number. -/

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

open Scaling.Record.Contact (bounded_count isolated crossing_one isolated_one Bounded mean_add mean_le extra count_le)
variable {b : ℕ → ℝ} {u : ℕ → ℕ} {H : ℝ}

def apart (b : Band) (V : Annulus) (j k l N : ℕ) :=
  cost b j (isolated V j (2^(j-k)) (2^(j-l)) (N := N))

theorem refine_cost (b : Band) (V : Annulus) {k l : ℕ} (hkl : k+2 ≤ l)
    (hl : l ≤ j) (N : ℕ) :
    cost b j (crossing V j (N := N)) + score b V j k N ≤ apart b V j k l N +
      score b V j l N := by
  have h : 4 * 2^(j-l) ≤ (2:ℕ)^(j-k) := by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs := bounded_count N V.C V.a V.A j (2^(j-k))
  have ht := bounded_count N V.C V.a V.A j (2^(j-l))
  have hc : Bounded (crossing V j (N := N)) := ⟨1,crossing_one V j⟩
  have hi : Bounded (isolated V j (2^(j-k)) (2^(j-l)) (N := N)) :=
    ⟨1,isolated_one V j _ _⟩
  unfold apart score Aperture.cost
  rw [← add_div,← add_div,← mean_add _ _ hc hs,← mean_add _ _ hi ht]
  refine div_le_div_of_nonneg_right (mean_le _ _ ?_ (extra V j h)) (sq_nonneg _)
  exact ⟨1 + (box (V.C * 2^j)).card,fun x y =>
    Nat.add_le_add (isolated_one V j _ _ x y) (count_le ..)⟩

def Isolated (h : Plateau b u H) (V : Annulus) (d : ℝ) : Prop :=
  ∃ᶠ k in atTop, ∀ l ≥ k+2, ∃ᶠ n in atTop, ∃ᶠ N in atTop,
    d / 2 ≤ apart (row h n) V (u n) k l N

theorem isolation (hp : Plateau b u H) (hcross : Crossing D V d) (hd : 0 < d)
    (hD : 0 < D) {L : ℕ} {P : ℝ} (hs : ∀ k ≥ L, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      score (row hp n) V (u n) k N ≤ P) :
    Isolated hp V d := by
  by_contra hn
  unfold Isolated at hn
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp (not_frequently.mp hn)
  push Not at hk
  have hh (r : ℕ) : ∃ k ≥ max L k₀, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      r * (d/2) ≤ score (row hp n) V (u n) k N := by
    induction r with
    | zero =>
      refine ⟨_,le_rfl,Eventually.of_forall fun n => Eventually.of_forall fun N => ?_⟩
      rw [Nat.cast_zero,zero_mul]
      exact cost_nonneg ..
    | succ r ih =>
      obtain ⟨k,hk',hg⟩ := ih
      obtain ⟨l,hl,he⟩ := hk k (by omega)
      refine ⟨l,by omega,?_⟩
      filter_upwards [hp.large.eventually (eventually_ge_atTop (max V.L l)),
        hp.short.eventually_le_const hD,hg,he] with n hn hw hg he
      filter_upwards [hcross (row hp n) _ ((le_max_left ..).trans hn) hw,hg,he] with N ha hg he
      have hb : d ≤ cost (row hp n) (u n) (crossing V (u n) (N := N)) :=
        (le_div_iff₀ (sq_pos_of_pos (free_axial_pos (in_band (hp.band n)).1 _))).mpr ha
      have hf := refine_cost (row hp n) V hl ((le_max_right ..).trans hn) N
      rw [Nat.cast_succ]
      linarith only [hg,he,hb,hf]
  obtain ⟨r,hr⟩ := exists_nat_gt (P/(d/2))
  obtain ⟨k,hl,hk'⟩ := hh r
  obtain ⟨n,h₁,h₂⟩ := (hk'.and (hs k ((le_max_left ..).trans hl))).exists
  obtain ⟨N,hl,hu⟩ := (h₁.and h₂).exists
  exact ((div_lt_iff₀ (half_pos hd)).mp hr).not_ge (hl.trans hu)

theorem Plateau.isolated (hp : Plateau b u H) (ht : Current.BoundedTwist)
    (hD : 0 < D) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L)
    {η C : ℝ} (hs : Length.Return.Powers D η C) (hη : 0 < η) (hC : 0 < C) :
    ∃ (V : Annulus) (d : ℝ), 20 ≤ V.a * 2^V.L ∧ 0 < d ∧ Isolated hp V d := by
  obtain ⟨V,d,h,hm,hd',hcross,h₁,h₂⟩ := margins ht hd hc hL hK hr
  obtain ⟨A,hA,ha⟩ := nearby hs hη hC hd hc (h.L+4)
  obtain ⟨_,_,hf⟩ := hp.packing h h₁ h₂ hD hA ha
  exact ⟨V,d,hm,hd',isolation hp hcross hd' hD hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
