module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Edge
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Cost

/-! Decomposition of the price decrease on the good sites into the tested
velocity and a near-face remainder, centerstep/transfer.md. The normalized
coefficient is defined by zero at vanishing squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset
open Coordinate (phi clip)
open Transport (point point_mem)
open Angular (visits)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D b h s M : ℝ} {d : V → ℝ} {z : (V → ℝ) × (V → ℝ)}
  {c : ℝ → ℝ} {i : V}
local notation "P" => ((V → ℝ) × (V → ℝ))
local notation "U" => Set.Icc (0:ℝ) 1

def remainder (b : ℝ) (d : V → ℝ) (h s : ℝ) (z : P) (i : V) : ℝ :=
  if i ∈ bad h z then 0 else
    (z.1 i - z.2 i) * (1 - phi b (d i) (point s z i) ^ 2)

def fraction (b : ℝ) (d : V → ℝ) (h s : ℝ) (z : P) (i : V) : ℝ :=
  remainder b d h s z i / raised (bad h z) d (point s z) i

theorem remainder_le (hb : 0 < b) (h : ℝ) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    (hs : s ∈ U) (i : V) :
    0 ≤ remainder b d h s z i ∧ remainder b d h s z i ≤ raised (bad h z) d (point s z) i := by
  have hw := point_mem hz hs
  have hm := raised_mem (bad h z) hw
  rw [remainder]
  split
  · exact ⟨le_rfl, hm.1 i⟩
  · rename_i hi
    have hx : point s z i ∈ Set.Icc 0 (d i) := ⟨hw.1 i, hw.2 i⟩
    have hq : phi b (d i) (point s z i) ^ 2 ≤ 1 := pow_le_one₀ (Coordinate.phi_nonneg hb hx) (Coordinate.phi_le_one hb hx)
    rw [raised_of_notMem hi]
    exact ⟨mul_nonneg (sub_nonneg.mpr (ho i)) (sub_nonneg.mpr hq),
      (mul_le_of_le_one_right (sub_nonneg.mpr (ho i))
        (sub_le_self _ (sq_nonneg _))).trans (delta_le_point ho hs hi)⟩

theorem fraction_mem (hb : 0 < b) (h : ℝ) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    (hs : s ∈ U) : fraction b d h s z ∈ Set.Icc 0 1 := by
  have hn := (raised_mem (bad h z) (point_mem hz hs)).1
  have hr := remainder_le hb h hz ho hs
  exact ⟨fun i => div_nonneg (hr i).1 (hn i), fun i => div_le_one_of_le₀ (hr i).2 (hn i)⟩

theorem fraction_mul (hb : 0 < b) (h : ℝ) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    (hs : s ∈ U) (i : V) :
    fraction b d h s z i * raised (bad h z) d (point s z) i = remainder b d h s z i := by
  obtain ⟨h₀, h₁⟩ := remainder_le hb h hz ho hs i
  rw [fraction]
  rcases (h₀.trans h₁).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact h₀.antisymm (h₁.trans he.ge)
  · exact div_mul_cancel₀ _ he.ne'

theorem fraction_cost (hb : 0 < b) (hh : h ≤ b) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    (hs : s ∈ U) :
    ∑ i, fraction b d h s z i * raised (bad h z) d (point s z) i ≤ edge b d z := by
  refine sum_le_sum fun i _ => ?_
  rw [fraction_mul hb h hz ho hs, remainder]
  split
  · exact gap_nonneg b d ho i
  · rename_i hi
    exact cutoff_le_gap hb hh d ho hs hi

theorem drop_site (hn : Network u v J D) (hd : Split.Box d) (t : E → ℝ) (hb : 0 < b)
    (hc : ∀ a ∈ Set.Icc 0 h, deriv c a = a) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    (hs : s ∈ U) (i : V) :
    grad u v J t d (bad h z) (point s z) i * (z.1 i - z.2 i) ≤
      G u v J t b d (bad h z) (point s z) i * Heat.weightedSpeed (clip b ∘ d) c s z i +
        fraction b d h s z i * visits u v J t (raised (bad h z) d (point s z)) i := by
  have hw := point_mem hz hs
  have hr := (remainder_le hb h hz ho hs i).1
  rw [visits, ← mul_assoc (fraction _ _ _ _ _ _), fraction_mul hb h hz ho hs]
  by_cases hi : i ∈ bad h z
  · rw [remainder, G, ite_eq_left hi, ite_eq_left hi, zero_mul, zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (grad_on hn hd t hw hi).2 (sub_nonneg.mpr (ho i))
  have hv : Heat.weightedSpeed (clip b ∘ d) c s z i =
      phi b (d i) (point s z i) * (z.1 i - z.2 i) := by
    change clip b (d i) (point s z i) * deriv c (z.1 i - z.2 i) = _
    rw [Coordinate.clip_eq ⟨hw.1 i, hw.2 i⟩,
      hc _ ⟨sub_nonneg.mpr (ho i), (notMem_bad hi).1.le⟩]
  rw [G_eq t hi, hv]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (grad_le hn t (bad h z) hw i) hr))
  rw [remainder, ite_eq_right hi]
  exact le_of_eq (by ring)

theorem drop_le (hn : Network u v J D) (hd : Split.Box d) (t : E → ℝ) (hb : 0 < b)
    (hh : h ≤ b) (hc : ∀ a ∈ Set.Icc 0 h, deriv c a = a) (hM : 0 < M) (L : ℝ)
    (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1) (hs : s ∈ U) :
    drop u v J t d (bad h z) s z ≤
      via u v J t b d h c s z + M⁻¹ * budget u v J t d (bad h z) L (point s z) +
        (M⁻¹ * Angular.price D (2*M)) * edge b d z := by
  have h₁ := sum_le_sum (s := univ) fun i _ => drop_site hn hd t hb hc hz ho hs i
  rw [sum_add_distrib] at h₁
  have h₂ := weighted_visits_le hn hd t (bad h z) L (point_mem hz hs) hM (fraction_mem hb h hz ho hs)
  have h₃ := mul_le_mul_of_nonneg_left (fraction_cost hb hh hz ho hs)
    (mul_nonneg (inv_nonneg.mpr hM.le) (Angular.price_nonneg D (2*M)))
  unfold drop via
  linarith only [h₁, h₂, h₃]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
