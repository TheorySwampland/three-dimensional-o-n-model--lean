module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Periodic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold

/-! At fixed radius the ordinary and the marked comparisons hold
simultaneously at every translated center on all sufficiently large
periodic cubes. The constants do not depend on the side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter StatisticalMechanics NonGaussian
open PhaseDiagram.Threshold (Side Cube)
open XY
open Jump (tile)
open Scaling.Collision.Fusion (B)
open Critical (slidingConstant)
open Region (place)

theorem Retained.periodic_fixed {Q : Band → ℕ → Prop} {ρ F e : ℝ} (h : Retained Q ρ F)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F)
    (he : 0 < e) (hw : ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (β : Band) (t : ℕ),
      1 ≤ t → Q β t → Remote.Wide β e L t) :
    ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ t : ℕ, 1 ≤ t → Q Label.critical t →
      Charge.Regular (B (freeState betaChi)) (-ρ) F t →
      ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (place o z)) q → ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (Region.graph P) q D (place o) (tile (2*t) z)
          K (e * Weak.level betaChi t ^ 2) (B (freeState betaChi) t) := by
  obtain ⟨K₁,hk₁,L₁,h₁,hp⟩ := h.physical_fixed hρ hρ' hF he hw
  obtain ⟨K₂,_,L₂,_,hs⟩ := h.free_spread hρ hρ' hF he
  obtain ⟨K₀,hk,hk',hu,hc⟩ := ((eventually_ge_atTop K₁).and
    ((eventually_ge_atTop (2*K₂)).and ((eventually_ge_atTop 2744).and
      (eventually_ge_atTop (288 * slidingConstant / e))))).exists
  refine ⟨K₀,hk₁.trans hk,max L₁ L₂,h₁.trans (le_max_left ..),?_⟩
  intro K hK L hL t ht ht' hr
  have hb : 0 < B (freeState betaChi) t := (Return.Active.band Label.critical).amplitude_pos _
  have hg : 0 < e * Weak.level betaChi t ^ 2 :=
    mul_pos he (sq_pos_of_pos (Weak.level_pos (in_band Label.critical.property) ht))
  have hK' : 0 < K := zero_lt_one.trans_le (hk₁.trans (hk.trans hK))
  have hk₂ : K₂ ≤ K/2 := (le_div_iff₀' two_pos).mpr (hk'.trans hK)
  have hl := (le_max_left ..).trans hL
  filter_upwards [Torus.upper t (mul_pos (mul_pos (half_pos hK') hg) hb),
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(L*t)))]
    with P hupper hside o z q hq D hD hn
  have hf : Linear.Clear (1 : ↥(box (L*t)) → ℝ) (-z+z) (L*t) :=
    ⟨zero_le_one,le_rfl,fun x hx => by simpa using hx,fun _ _ => rfl⟩
  obtain ⟨hpair,hfour⟩ := hupper o z q hq.2.1
  have hrow := (Remote.row_cost Label.critical ht hn he (hu.trans hK)
    ((div_le_iff₀ he).mp (hc.trans hK)) z).2
  exact Torus.lift hside (h₁.trans hl) hq hrow hpair hfour hD
    (hp K (hk.trans hK) L hl Label.critical t ht ht' hr _ _ z _ hf D hD hn)
    (hs (K/2) hk₂ L ((le_max_right ..).trans hL) Label.critical t ht ht' hr _ _ z _ hf D hD hn)

theorem Retained.periodic {Q : Band → ℕ → Prop} {ρ F : ℝ} (h : Retained Q ρ F)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F)
    (hw : ∃ e > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (β : Band) (t : ℕ),
      1 ≤ t → Q β t → Remote.Wide β e L t) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ t : ℕ, 1 ≤ t → Q Label.critical t →
      Charge.Regular (B (freeState betaChi)) (-ρ) F t →
      ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (place o z)) q → ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (Region.graph P) q D (place o) (tile (2*t) z)
          K (e * Weak.level betaChi t ^ 2) (B (freeState betaChi) t) := by
  obtain ⟨e,he,hl⟩ := hw
  exact ⟨e,he,h.periodic_fixed hρ hρ' hF he hl⟩

theorem periodic {ρ c F : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (hd : Density 0 c) (hc : 0 < c) (hF : 1 ≤ F) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ t : ℕ, 1 ≤ t →
      Charge.Regular (B (freeState betaChi)) (-ρ) F t →
      ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (place o z)) q → ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (Region.graph P) q D (place o) (tile (2*t) z)
          K (e * Weak.level betaChi t ^ 2) (B (freeState betaChi) t) := by
  obtain ⟨e,he,K,hK,L,hL,h⟩ :=
    (retained hρ hρ' hF hc hd).periodic hρ hρ' hF (wide_integer hd hc)
  refine ⟨e,he,K,hK,L,hL,fun k hk l hl t ht => h k hk l hl t ht ?_⟩
  change (t:ℝ) * m betaChi ≤ 0
  rw [m_betaChi,mul_zero]

theorem periodic_inner {ρ c F : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (hc : 0 < c) (hF : 1 ≤ F) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ t : ℕ, 1 ≤ t → Remote.Inner betaChi c t →
      Charge.Regular (B (freeState betaChi)) (-ρ) F t →
      ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (place o z)) q → ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (Region.graph P) q D (place o) (tile (2*t) z)
          K (e * Weak.level betaChi t ^ 2) (B (freeState betaChi) t) :=
  (retained_inner hρ hρ' hF hc).periodic hρ hρ' hF (Remote.wide hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
