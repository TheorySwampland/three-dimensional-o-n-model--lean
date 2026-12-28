module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Density

/-! The same two constants work for physical boxes at all
temperatures in the band and for the critical periodic limit.
An integer-radius charge history supplies the magnetic comparison
at that radius. No hypothesis at a larger radius is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter StatisticalMechanics NonGaussian
open PhaseDiagram.Threshold (Side Cube)
open XY
open Jump (tile)
open Scaling.Collision.Fusion (A B)
open Critical (slidingConstant slidingConstant_pos)
open Arrival (place)

variable {ρ F : ℝ}

theorem inner (hρ : 0 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) :
    ∃ c > (0:ℝ), ∀ (β : Band) (t : ℕ), 1 ≤ t →
      Charge.Regular (B (freeState β)) (-ρ) F t → Remote.Inner β c t := by
  obtain ⟨c,hc,h⟩ := Compare.multiple hρ hh (enlarge_one hρ hF) 12
  have hl := slidingConstant_pos
  refine ⟨c / slidingConstant, div_pos hc hl, ?_⟩
  intro β t ht hr x hx
  let j := Nat.log 2 t
  have hs : 0 < (2:ℕ)^j := by positivity
  have hst : 2^j ≤ t := Nat.pow_log_le_self _ (by omega)
  have hu : t < 2^j * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hr' := (change_radius hρ β hs hst (by omega) hF hr).2
  have hm := h β j hr' x (Critical.Cut.box_subset (by omega) hx)
  rw [Weak.level_sq (in_band β.property)]
  refine (mul_le_mul_of_nonneg_left (density_larger β hs hst) (div_pos hc hl).le).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hl.ne']
  exact hm

theorem uniform (hρ : 0 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      (∀ (β : Band) (t : ℕ), 1 ≤ t → Charge.Regular (B (freeState β)) (-ρ) F t →
        ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
        ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
          Local (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
            K (e * Weak.level β t ^ 2) (B (freeState β) t)) ∧
      (∀ t : ℕ, 1 ≤ t → Charge.Regular (B (freeState betaChi)) (-ρ) F t →
        ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
        Fresh (ball (L*t) (Region.place o z)) q → ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
          Local (Region.graph P) q D (Region.place o) (tile (2*t) z)
            K (e * Weak.level betaChi t ^ 2) (B (freeState betaChi) t)) := by
  obtain ⟨c,hc,h⟩ := inner hρ hh hF
  have hs := retained_inner hρ hh hF hc
  obtain ⟨e,he,hw⟩ := Remote.wide hc
  obtain ⟨K₁,hK₁,L₁,hL₁,h₁⟩ := hs.physical_fixed hρ hh hF he hw
  obtain ⟨K₂,_,L₂,_,h₂⟩ := hs.periodic_fixed hρ hh hF he hw
  refine ⟨e,he,max K₁ K₂,hK₁.trans (le_max_left ..),max L₁ L₂,hL₁.trans (le_max_left ..),?_⟩
  intro K hk L hl
  constructor
  · exact fun β t ht hr => h₁ K ((le_max_left ..).trans hk) L ((le_max_left ..).trans hl)
      β t ht (h β t ht hr) hr
  · exact fun t ht hr => h₂ K ((le_max_right ..).trans hk) L ((le_max_right ..).trans hl)
      t ht (h Label.critical t ht hr) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
