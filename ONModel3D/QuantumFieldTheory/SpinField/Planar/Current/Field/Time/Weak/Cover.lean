module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use every translate and discard a site only when too few of its windows retain it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open Twist.Row.Jump (tile tile_card tile_load load load_nonneg load_sum load_bound tile_size mem_tile)
open Critical (mem_box_norm)
open StatisticalMechanics

variable {s t : ℕ} {z i : Site}

/-- A band large enough for every sampled tile. -/
def region (s t : ℕ) := box (2*s+3*t)

/-- Extra translates supply full coverage at the outermost faces. -/
def centers (s t : ℕ) := box (2*s+4*t)

theorem covers (hz : z ∈ box (2*s)) : tile t z ⊆ region s t := by
  intro i hi
  rw [region,mem_box_norm]
  exact (norm_le_norm_sub_add i z).trans
    ((add_le_add (mem_box_norm.mp (mem_tile.mp hi)) (mem_box_norm.mp hz)).trans
      (by push_cast; exact le_of_eq (by ring)))

theorem inside (hs : 7*t ≤ s) (hz : z ∈ centers s t) :
    tile t z ⊆ box (3*s) := by
  intro i hi
  rw [mem_box_norm]
  exact (norm_le_norm_sub_add i z).trans
    ((add_le_add (mem_box_norm.mp (mem_tile.mp hi)) (mem_box_norm.mp hz)).trans
      (by exact_mod_cast (show 3*t + (2*s+4*t) ≤ 3*s by omega)))

theorem centers_subset (hs : 7*t ≤ s) : centers s t ⊆ box (3*s) :=
  Critical.Cut.box_subset (by omega : 2*s+4*t ≤ 3*s)

theorem region_subset (hs : 7*t ≤ s) : region s t ⊆ box (3*s) :=
  Critical.Cut.box_subset (by omega : 2*s+3*t ≤ 3*s)

theorem covered (hi : i ∈ region s t) :
    (t:ℝ)^3 ≤ load (centers s t) (tile t) (fun _ => 1) i := by
  have hh : (box t).image (fun x => i-x) ⊆ (centers s t).filter (fun z => i ∈ tile t z) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,mem_tile.mpr ?_⟩
    · exact (norm_sub_le i x).trans ((add_le_add (mem_box_norm.mp hi) (mem_box_norm.mp hx)).trans
        (by exact_mod_cast (show (2*s+3*t)+t ≤ 2*s+4*t by omega)))
    rw [sub_sub_cancel]
    exact Critical.Cut.box_subset (by omega : t ≤ 3*t) hx
  have he := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ (fun x y he => sub_right_inj.mp he)] at he
  rw [load,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (Critical.cube_le_card_box t).trans he

def outside (t : ℕ) (E : Site → Finset Site) (z : Site) := tile t z \ E z

def excluded (s t : ℕ) (E : Site → Finset Site) :=
  (region s t).filter (fun i => (t:ℝ)^3/2 ≤ load (centers s t) E (fun _ => 1) i)

theorem excluded_subset (s t : ℕ) (E : Site → Finset Site) : excluded s t E ⊆ region s t :=
  Finset.filter_subset ..

variable {E : Site → Finset Site}

theorem residual (hi : i ∈ region s t \ excluded s t E) :
    (t:ℝ)^3/2 ≤ load (centers s t) (outside t E) (fun _ => 1) i := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  have hm : load (centers s t) E (fun _ => 1) i < (t:ℝ)^3/2 :=
    lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hh : load (centers s t) (tile t) (fun _ => 1) i ≤
      load (centers s t) (outside t E) (fun _ => 1) i + load (centers s t) E (fun _ => 1) i := by
    simp only [load,outside,Finset.mem_sdiff,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => by
      by_cases h : i ∈ E z <;> by_cases k : i ∈ tile t z <;> simp [h,k]
  linarith only [hh,hm,covered hi]

theorem removed_count (ht : 1 ≤ t) (hs : 7*t ≤ s) (hE : ∀ z ∈ centers s t, E z ⊆ tile t z)
    {D R : ℝ} (hd : 0 ≤ D) (hr : 0 < R)
    (hc : ∀ z ∈ centers s t, ((E z).card:ℝ) ≤ D*(t:ℝ)^3/R) :
    ((excluded s t E).card:ℝ) ≤ 686*D*(s:ℝ)^3/R := by
  let L := load (centers s t) E (fun _ => 1)
  have hl : (∑ _i ∈ excluded s t E, (t:ℝ)^3/2) ≤ ∑ i ∈ box (3*s), L i := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      ((excluded_subset s t E).trans (region_subset hs))
      (fun i _ _ => show 0 ≤ L i from load_nonneg _ _ _ (fun _ _ => zero_le_one) i))
    exact Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
  have hp := load_bound (centers s t) E (fun _ => 1)
    (fun z hz => (hE z hz).trans (inside hs hz)) (fun _ _ => zero_le_one) hc
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hp hl
  have hb : ((centers s t).card:ℝ) ≤ 343 * (s:ℝ)^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card (centers_subset hs))).trans
      (tile_size (by omega : 1 ≤ s)).2
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ)^3/2)
  exact (hl.trans hp).trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by ring))

theorem sum_covered (hs : 7*t ≤ s) {T : Site → ℝ} (hT : ∀ i, 0 ≤ T i) :
    (t:ℝ)^3/2 * ∑ i ∈ region s t \ excluded s t E, T i ≤
      ∑ z ∈ centers s t, ∑ i ∈ outside t E z, T i := by
  have hu (z) (hz : z ∈ centers s t) : outside t E z ⊆ box (3*s) :=
    Finset.sdiff_subset.trans (inside hs hz)
  have he := load_sum _ _ (fun _ => 1) hu T
  simp only [one_mul] at he
  rw [he,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    ((show region s t \ excluded s t E ⊆ region s t from Finset.sdiff_subset).trans (region_subset hs))
    (fun i _ _ => mul_nonneg (load_nonneg _ _ _ (fun _ _ => zero_le_one) i) (hT i)))
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (residual hi) (hT i)

theorem sum_means (hs : 7*t ≤ s) {G : Site → ℝ} (hG : ∀ i, 0 ≤ G i) :
    (∑ z ∈ centers s t, (∑ i ∈ tile t z, G i) / (tile t z).card) ≤
      ∑ i ∈ box (3*s), G i := by
  let w := fun _ : Site => ((box (3*t)).card:ℝ)⁻¹
  have hw (i) : load (centers s t) (tile t) w i ≤ 1 :=
    tile_load (fun _ _ => Finset.Subset.refl _) (fun _ _ => le_rfl) _
  have he := load_sum (centers s t) (tile t) w (fun _ hz => inside hs hz) G
  simp only [w,inv_mul_eq_div] at he
  simp only [tile_card]
  rw [he]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hG i) (hw i)

theorem remainder (ht : 1 ≤ t) (hs : 7*t ≤ s)
    {T G : Site → ℝ} (hT : ∀ i, 0 ≤ T i) (hG : ∀ i, 0 ≤ G i)
    {F : ℝ} (hf : 0 ≤ F)
    (hl : ∀ z ∈ centers s t, ∑ i ∈ outside t E z, T i ≤
      F * ((∑ i ∈ tile t z, G i) / (tile t z).card)) :
    ∑ i ∈ region s t \ excluded s t E, T i ≤
      686 * ((s:ℝ)/t)^3 * F * ((∑ i ∈ box (3*s), G i) / (box (3*s)).card) := by
  have hq := (sum_covered hs hT (E := E)).trans (Finset.sum_le_sum hl)
  rw [← Finset.mul_sum] at hq
  have hu := hq.trans (mul_le_mul_of_nonneg_left (sum_means hs hG) hf)
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc := tile_size (by omega : 1 ≤ s)
  have hn : 0 < ((box (3*s)).card:ℝ) := (pow_pos hs' _).trans_le hc.1
  have hg := Finset.sum_nonneg (s := box (3*s)) fun i _ => hG i
  have h₁ := mul_le_mul_of_nonneg_right hc.2
    (mul_nonneg hf hg)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ)^3/2)
  refine hu.trans ?_
  field_simp
  linarith only [h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
end
