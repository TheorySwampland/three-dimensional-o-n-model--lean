module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local.Physical

/-! Local two-leg estimates in intact boxes of the physical
residual graph. The size threshold is removed before the constants
are used for the two-window comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter XY NonGaussian
open Jump (tile mem_tile)
open Scaling.Collision.Fusion (A B)
open Arrival (place)
open Scaling.Thermal.Length.Ratio
open Critical (slidingConstant slidingConstant_pos)

theorem Retained.free_spread {Q : Band → ℕ → Prop} {ρ F e : ℝ}
    (h : Retained Q ρ F) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F)
    (he : 0 < e) :
    ∃ K₀ > (0:ℝ), ∃ L₀ : ℕ, 6 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t → Q β t →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card → ∀ i ∈ D, ∃ V,
        Spread (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * Weak.level β t ^ 2) (B (freeState β) t) i V ∧
          FreeBounds β K (e * Weak.level β t ^ 2) (B (freeState β) t) i V := by
  obtain ⟨T,hT,R,hR,K,hK,hlarge⟩ := h.large_spread hρ hρ' hF he
  obtain ⟨J,_,hsmall⟩ := bounded_spread he hT
  refine ⟨max K J,hK.trans_le (le_max_left ..),R,hR,?_⟩
  intro U hu L hL β t ht hm hr N w z q hq D hs hn i hi
  rw [Weak.level_sq (in_band β.property)]
  rcases le_total T t with hl|hl
  · exact hlarge U ((le_max_left ..).trans hu) L hL β t hl hm hr N w z q hq D hs hn i hi
  · exact ⟨D,hsmall U ((le_max_right ..).trans hu) β t ht hl L (hR.trans hL)
      N w z q hq D hs i hi⟩

theorem Retained.spread {Q : Band → ℕ → Prop} {ρ F e : ℝ}
    (h : Retained Q ρ F) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F)
    (he : 0 < e) :
    ∃ K₀ > (0:ℝ), ∃ L₀ : ℕ, 6 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t → Q β t →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card → ∀ i ∈ D, ∃ V,
        Spread (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * Weak.level β t ^ 2) (B (freeState β) t) i V := by
  obtain ⟨K₀,hK,L₀,hL,h⟩ := h.free_spread hρ hρ' hF he
  refine ⟨K₀,hK,L₀,hL,?_⟩
  intro K hk L hl β t ht hm hr N w z q hq D hD hn i hi
  obtain ⟨V,hv,_⟩ := h K hk L hl β t ht hm hr N w z q hq D hD hn i hi
  exact ⟨V,hv⟩

theorem spread {ρ F c d e : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F) (hc : 0 < c) (hd : Density d c)
    (he : 0 < e) :
    ∃ K₀ > (0:ℝ), ∃ L₀ : ℕ, 6 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t → (t:ℝ) * m β ≤ d →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card → ∀ i ∈ D, ∃ V,
        Spread (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * Weak.level β t ^ 2) (B (freeState β) t) i V :=
  (retained hρ hρ' hF hc hd).spread hρ hρ' hF he

/-- Upgrade the dyadic magnetic lower bound to integer radii
without enlarging the mass window. -/
theorem wide_integer {d c : ℝ} (hd : Density d c) (hc : 0 < c) :
    ∃ e > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (β : Band) (t : ℕ), 1 ≤ t →
      (t:ℝ) * m β ≤ d → Remote.Wide β e L t := by
  obtain ⟨K,hK,hk⟩ := hd.magnetic_lower hc 12
  obtain ⟨e,he,L₀,h₀,hh⟩ := Remote.wide (inv_pos.mpr (mul_pos slidingConstant_pos hK))
  refine ⟨e,he,L₀,h₀,?_⟩
  intro L hL β t ht hm
  refine hh L hL β t ht ?_
  intro y hy
  let j := Nat.log 2 t
  have hj : 2^j ≤ t := Nat.pow_log_le_self _ (by omega)
  have hu : t < 2^j * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hm' : (2:ℝ)^j * m β ≤ d := by
    simpa only [Nat.cast_pow, Nat.cast_two] using window_mono (in_band β.property) hj hm
  have h₁ := hk β j hm' y (Critical.Cut.box_subset (by omega) hy)
  rw [Weak.level_sq (in_band β.property),
    inv_mul_le_iff₀ (mul_pos slidingConstant_pos hK), mul_assoc]
  exact (density_larger β (by positivity) hj).trans
    (mul_le_mul_of_nonneg_left h₁ slidingConstant_pos.le)

theorem Retained.physical_fixed {Q : Band → ℕ → Prop} {ρ F e : ℝ} (h : Retained Q ρ F) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F)
    (he : 0 < e) (hw' : ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (β : Band) (t : ℕ),
      1 ≤ t → Q β t → Remote.Wide β e L t) :
    ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t → Q β t →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * Weak.level β t ^ 2) (B (freeState β) t) := by
  obtain ⟨L₁,hL₁,hw⟩ := hw'
  obtain ⟨U,_,L₂,_,hs⟩ := h.spread hρ hρ' hF he
  obtain ⟨K₀,h₀,h₁,h₂⟩ := ((eventually_ge_atTop (2744:ℝ)).and
    ((eventually_ge_atTop U).and (eventually_ge_atTop (288 * slidingConstant / e)))).exists
  refine ⟨K₀,le_trans (by norm_num) h₀,max L₁ L₂,hL₁.trans (le_max_left ..),?_⟩
  intro K hk L hL β t ht hm hr N w z q hq D hD hn
  have hl := (le_max_left ..).trans hL
  have hp {u} (hu : u ∈ tile (2*t) z) := coordinates ((show 6 ≤ L₁ by omega).trans hl) hq hu
  have hv := hw L hl β t ht hm
  have hb := in_band β.property
  refine hv.physical (π := id) (q := q) (w := w) he ((Return.Active.band β).amplitude_pos _)
    ht hn hD (h₀.trans hk) ((div_le_iff₀ he).mp (h₂.trans hk)) hq ?_ ?_
      (hs K (h₁.trans hk) L ((le_max_right ..).trans hL) β t ht hm hr N w z q hq D hD hn)
  · intro u hu v hv h
    have heq : (place N w u).val = (place N w v).val := congrArg Subtype.val h
    rw [hp hu, hp hv] at heq
    exact add_left_cancel heq
  · intro u hu v hv
    have hh := Arrival.response_le hb.1.le hq.upper (place N w u) (place N w v)
    rw [hp hu,hp hv,add_sub_add_left_eq_sub] at hh
    exact hh.trans (le_mul_of_one_le_left ((Return.Active.band β).twoPoint_nonneg _) one_le_two)

theorem Retained.physical {Q : Band → ℕ → Prop} {ρ F : ℝ} (h : Retained Q ρ F) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F)
    (hw' : ∃ e > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (β : Band) (t : ℕ),
      1 ≤ t → Q β t → Remote.Wide β e L t) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t → Q β t →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * Weak.level β t ^ 2) (B (freeState β) t) := by
  obtain ⟨e,he,hl⟩ := hw'
  exact ⟨e,he,h.physical_fixed hρ hρ' hF he hl⟩

theorem physical {ρ d c F : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hd : Density d c) (hc : 0 < c) (hF : 1 ≤ F) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t → (t:ℝ) * m β ≤ d →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * Weak.level β t ^ 2) (B (freeState β) t) :=
  (retained hρ hρ' hF hc hd).physical hρ hρ' hF (wide_integer hd hc)

theorem physical_inner {ρ c F : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hc : 0 < c) (hF : 1 ≤ F) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ K ≥ K₀, ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t → Remote.Inner β c t →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
        Local (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * Weak.level β t ^ 2) (B (freeState β) t) :=
  (retained_inner hρ hρ' hF hc).physical hρ hρ' hF (Remote.wide hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
