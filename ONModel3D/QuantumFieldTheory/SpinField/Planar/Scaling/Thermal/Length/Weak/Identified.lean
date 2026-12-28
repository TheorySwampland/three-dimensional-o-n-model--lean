module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identified.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identified.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform

/-! The same local constants work at each ordinary test and at each test with a remote exterior block identified. Only the latter uses a larger susceptibility peak. The residual clocks outside the intact neighborhood may vary freely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge Arrival Filter
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open Current.Twist.Row.Label
open Current.Twist.Row.Label.Diagonal renaming Local → Data
open Current.Twist.Row.Jump (tile full)
open Critical (slidingConstant)
open Scaling.Collision.Fusion (B)
open XY (freeState)

namespace Identified

theorem uniform (ht : Current.BoundedTwist) :
    ∃ H ≥ (1:ℕ), ∀ {ρ F : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F →
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ ≥ (12:ℕ), ∀ K ≥ K₀, ∀ L ≥ L₀,
    (∀ (β : Band) (t : ℕ), 1 ≤ t → Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Data (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * level β t ^ 2) (B (freeState β) t)) ∧
    (∀ (β : Band) (i j : ℕ), j ≤ i → Weak.Peak β i →
      Charge.Regular (B (freeState β)) (-ρ) F (2^j) →
      ∀ (N l : ℕ), H+3 ≤ l → ∀ (R : Finset ↥(box N)), R.Nontrivial →
      ∀ (S : Finset (Option ↥(box N))),
      let G := identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R)
      ∀ w p, Remote.Frame G (oneRoot R) S p w (l*2^i) →
      (∀ u ∈ box (l*2^i), w+u ∈ box N) →
      ∀ (z : Site) (q : Option ↥(box N) → ℝ), q ≤ 1 →
      Linear.Clear (q ∘ oneRoot R) (w+z) (L*2^j) →
      full G q (oneRoot R ∘ place N w) β (2^i) →
      tile (2*2^j) z ⊆ box (3*2^i) →
      ∀ D ⊆ tile (2^j) z, ((↑(2^j:ℕ):ℝ)^3) ≤ D.card →
        Data G q D (oneRoot R ∘ place N w) (tile (2*2^j) z)
          K (e * level β (2^j)^2) (B (freeState β) (2^j))) := by
  obtain ⟨H,hH,hprice⟩ := price ht
  refine ⟨H,hH,?_⟩
  intro ρ F hρ hh hF
  have hρ₀ := zero_le_two.trans hρ
  obtain ⟨c,hc,hi⟩ := Diagonal.inner hρ₀ hh hF
  obtain ⟨e,he,L₀,h₀,hw⟩ := Remote.wide hc
  have ha := Diagonal.retained_inner hρ₀ hh hF hc
  obtain ⟨K₁,h₁,L₁,hL₁,hu⟩ := ha.physical_fixed hρ₀ hh hF he ⟨L₀,h₀,hw⟩
  obtain ⟨J,hJ,L₂,_,hV⟩ := ha.free_spread hρ₀ hh hF he
  obtain ⟨K₂,h₂,hp⟩ := hprice hρ hh hF hJ he
  obtain ⟨K₀,hk₁,hk₂,hk₃,hk₄⟩ := ((eventually_ge_atTop K₁).and
    ((eventually_ge_atTop K₂).and ((eventually_ge_atTop 2744).and
      (eventually_ge_atTop (288 * slidingConstant / e))))).exists
  refine ⟨e,he,K₀,h₁.trans hk₁,max L₀ (max L₁ L₂),h₀.trans (le_max_left ..),?_⟩
  intro K hk L hl
  obtain ⟨hl₀,hl₁,hl₂⟩ := (show L₀ ≤ L ∧ L₁ ≤ L ∧ L₂ ≤ L by simpa only [max_le_iff] using hl)
  constructor
  · exact fun β t ht' hr => hu K (hk₁.trans hk) L hl₁ β t ht' (hi β t ht' hr) hr
  intro β i j hij hpeak hr N l hl' R hR S G w p hf hroom z q hq hclear hfull hsub D hD hn
  have ht' : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hinner := hi β _ ht' hr
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := region hH hl' hR (one_le_pow₀ one_le_two) hroom hf
  exact transfer (hw L hl₀ β _ ht' hinner) he ((Return.Active.band β).amplitude_pos _)
    hJ h₂ (hk₂.trans hk) (hk₃.trans hk) ((div_le_iff₀ he).mp (hk₄.trans hk))
    ht' hn hD hsub hclear ht₃ ht₄ hfull
    (hV J le_rfl L hl₂ β _ ht' hinner hr N w z _ hclear D hD hn)
    (hp β i j hij hpeak hr N R w (place N w) ht₁ ht₂ q hq)

end Identified
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
