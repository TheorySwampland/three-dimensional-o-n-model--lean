module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

/-! The alternative comparison that requires no two-label input.
Every selected window pays for its own ordinary row. The multiplicity
of any sampled site is bounded by a single volume normalization. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory Scaling.Thermal Scaling.Thermal.Length
open NonGaussian.Bridge (response response_nonneg continuous_response arrival_sum ordinary_total)
open Scaling.Thermal.Length.Weak.Choose
open Scaling.Thermal.Length.Weak (level level_pos level_sq ghost reach erase erase_nonneg)
open NonGaussian (betaChi)
open scoped ENNReal

variable {s t n L : ℕ}

theorem grid_sum (hs : 1 ≤ s) (ht : 6*t ≤ s) {R : Site → ℝ} (hR : ∀ i, 0 ≤ R i) :
    (∑ z ∈ box (2*s), Weak.Choose.weight s z * ∑ i ∈ tile t z, R i) ≤
      normal s t * ∑ i ∈ box (3*s), R i := by
  let w (z : Site) := Weak.Choose.weight s z / normal s t
  have hp := normal_pos hs t
  have h₀ (i : Site) : load (box (2*s)) (tile t) (Weak.Choose.weight s) i ≤ normal s t := by
    have hu : ∀ z ∈ box (2*s), w z ≤ ((box (3*t)).card:ℝ)⁻¹ := fun z _ => charge_unit hs t z
    have he := tile_load (U := tile t) (fun _ _ => Finset.Subset.refl _) hu i
    rw [← div_le_one hp]
    simpa only [load,w,Finset.sum_div,ite_div,zero_div] using he
  rw [load_sum _ _ _ (fun _ h => tile_subset ht h),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h₀ i) (hR i)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {Z : Finset Site} {w : Site → ℝ} {A : Site → I → Prop} {Q : ℝ}
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (a b : I)

theorem grid_bill (hq : 0 ≤ q) (z : Site) (T : Finset α) (P : α → I) :
    bill Z w A Q G q a b z (Weak.Choose.row G T P z) ≤
      ENNReal.ofReal (∑ i ∈ T, response G q a (P i)) := by
  let F (i : α) (j : I) (r : I → ℝ) := ENNReal.ofReal (response G r j (P i))
  have h (i) : bill Z w A Q G q a b z (F i) ≤ ENNReal.ofReal (response G q a (P i)) := by
    refine (bill_upper G hq a b (P i) z).trans ?_
    rw [← ordinary_total G hq]
    refine tsum_le_tsum fun u => mul_le_of_le_one_left zero_le ?_
    unfold flag
    split <;> simp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..)]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun i _ => h i))
  unfold bill
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun p => ?_
  rw [← Finset.mul_sum]
  exact congrArg (_ * ·) (arrival_sum G T _ _ _ _ (F := fun i t => F i p.val.2 (t 0))
    (fun i => ((continuous_response G _ _).measurable.ennreal_ofReal).comp
      (measurable_pi_apply 0)))

theorem grid_draw (hq : 0 ≤ q) (hs : 1 ≤ s) (ht : 6*t ≤ s) (P : Site → I) :
    draw (box (2*s)) (Weak.Choose.weight s) A Q G q a b
        (fun z => Weak.Choose.row G (tile t z) P z) ≤
      ENNReal.ofReal (normal s t * (∑ i ∈ box (3*s), response G q a (P i))) := by
  have he := grid_sum hs ht (R := fun i => response G q a (P i))
    (fun _ => response_nonneg ..)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun z _ => mul_nonneg (weight_nonneg s z) (Finset.sum_nonneg fun _ _ => response_nonneg ..))]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [ENNReal.ofReal_mul (weight_nonneg s z)]
  exact mul_le_mul_right (grid_bill G a b hq z _ _) _

variable {h f K β : ℝ} (S : Finset I) (hh : 0 ≤ h) (P : Site → I)
    (p : I → Site) {r : Option I → ℝ}

theorem grid_income (ht : 1 ≤ t) (hs : 6*t ≤ s)
    (hl : L*t ≤ s) (ha : p a ∉ box (3*s)) (hr : 0 ≤ r) (hK : 0 ≤ K) (hf : 0 ≤ f)
    (h : ∀ z ∈ box (2*s), ∀ j u, At (ghost G S hh) (erase*r) none
        (Weak.target p z (L*t)) j u →
      (reach (ghost G S hh) (Function.update u none (r none)) j none (Weak.target p z t)).toReal *
        level β t^2 ≤ K * mean (ghost G S hh) u (some ∘ P) (tile t z) j * f) (n : ℕ) :
    ENNReal.ofReal (((box (3*t)).card:ℝ) * level β t^2) * income G S hh p a r s t n L 0 0 ≤
    ENNReal.ofReal (K*f) *
      ENNReal.ofReal (normal s t * ∑ i ∈ box (3*s), response G (r ∘ some) a (P i)) := by
  let W := ghost G S hh
  let A := fun z => Weak.target p z (L*t)
  let J := limit s t n
  let T := box (2*s)
  let R := fun z => Weak.Choose.row W (tile t z) (some ∘ P) z
  let F := suffix W r none (fun z => Weak.target p z t) 0 0
  have hq : 0 ≤ erase*r := mul_nonneg erase_nonneg hr
  have hF (z j) : Measurable (F z j) := suffix_measurable W r none _ _ _ measurable_const z j
  have hR (z j) : Measurable (R z j) := row_measurable _ _ _ z j
  have h₀ := grid_draw (A := A) (Q := J) W (some a) none hq (by omega) hs (some ∘ P)
  simp only [Function.comp_apply,Weak.response_erase,W] at h₀
  refine le_trans ?_ (mul_le_mul_right h₀ _)
  unfold income collect
  rw [← draw_mul T _ A J W _ _ _ _ hF, ← draw_mul T _ A J W _ _ _ _ hR]
  refine draw_mono hq (outside p a ha hl) fun z hz j u he => ?_
  have hp : 0 ≤ Function.update u none (r none) :=
    (reset_nonneg hr he.entered.nonnegative he.entered.decrease).1
  have hn := Weak.reach_finite (A := Weak.target p z t) (a := j) (b := none) W hp
  have hc : 0 < ((box (3*t)).card:ℝ) := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    positivity
  have h₁ := mul_le_mul_of_nonneg_left (h z hz j u he) hc.le
  rw [mean,tile_card] at h₁
  have h₂ : (box (3*t)).card * level β t^2 *
      (reach W (Function.update u none (r none)) j none (Weak.target p z t)).toReal ≤
      K*f * ∑ i ∈ tile t z, response W u j ((some ∘ P) i) := by
    refine le_trans (le_of_eq (by ring)) (h₁.trans_eq ?_)
    unfold W
    field_simp
  have h₃ := ENNReal.ofReal_le_ofReal h₂
  rw [ENNReal.ofReal_mul (show 0 ≤ (box (3*t)).card * level β t^2 by positivity),
    ENNReal.ofReal_toReal hn,ENNReal.ofReal_mul (mul_nonneg hK hf),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..)] at h₃
  simpa only [F,R,suffix,Pi.zero_apply,le_refl,ite_true,Weak.Choose.row] using h₃


variable {B Y U : ℝ}

noncomputable def coverPrice (L : ℕ) (β K : ℝ) (s t : ℕ) :=
  343 * premium L * ((t:ℝ)/s) * (X β s/X β t) * K

theorem grid_price (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hb : (s:ℝ)/t * B ≤ premium L * (U / normal s t))
    (hu : ((box (3*t)).card:ℝ) * level β t^2 * U ≤ K*f * (normal s t * Y)) :
    B * level β s^2 ≤ coverPrice L β K s t * (Y / (box (3*s)).card) * f := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hn := normal_pos hs t
  have hC := premium_pos L
  have h₀ : 0 < ((box (3*s)).card:ℝ) :=
    (pow_pos hs' 3).trans_le (tile_size hs).1
  have hx := positive hβ t
  have hy := positive hβ s
  have h₁ : X β t * U ≤ K*f * (normal s t * Y) := by
    refine le_trans ?_ hu
    exact mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by rw [level_sq hβ]; field_simp))
      (mul_le_mul_of_nonneg_right (tile_size ht).1 (sq_nonneg (level β t)))) hU
  have h₂ : ((box (3*s)).card:ℝ) * level β s^2 ≤ 343 * X β s :=
    (mul_le_mul_of_nonneg_right (tile_size hs).2 (sq_nonneg _)).trans_eq
      (by rw [level_sq hβ]; field_simp)
  apply le_of_mul_le_mul_right _ h₀
  refine le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_left h₂ hB) ?_)
  have h₃ : B ≤ premium L * (U / normal s t) * ((t:ℝ)/s) :=
    le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_right hb (by positivity))
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_
  unfold coverPrice
  exact le_trans (le_of_eq (by field_simp))
    ((mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 343 * premium L * ((t:ℝ)/s) * X β s / (normal s t * X β t) by positivity)).trans_eq
      (by field_simp))

theorem grid (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hL : 6 ≤ L)
    (hw : width L * t ≤ s) (ha : p a ∉ box (3*s))
    (hedge : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hf : 0 ≤ f)
    (h : ∀ z ∈ box (2*s), ∀ j u, At (ghost G S hh) (erase*r) none
        (Weak.target p z (L*t)) j u →
      (reach (ghost G S hh) (Function.update u none (r none)) j none (Weak.target p z t)).toReal *
        level β t^2 ≤ K * mean (ghost G S hh) u (some ∘ P) (tile t z) j * f) :
    (reach (ghost G S hh) r (some a) none (Weak.target p 0 s)).toReal * level β s^2 ≤
      coverPrice L β K s t * mean G (r ∘ some) P (box (3*s)) a * f := by
  obtain ⟨hl,hs⟩ := widths hw
  obtain ⟨n,hn,hn',hn''⟩ := layers ht hs
  have hs' : 1 ≤ s := by omega
  have hc : 0 < ((box (3*t)).card:ℝ) * level β t^2 :=
    mul_pos ((pow_pos (Nat.cast_pos.mpr ht) 3).trans_le (tile_size ht).1)
      (sq_pos_of_pos (level_pos hβ ht))
  have hY : 0 ≤ ∑ i ∈ box (3*s), response G (r ∘ some) a (P i) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  have h₀ := grid_income G a S hh P p ht (by omega : 6*t ≤ s) hl ha hr hK hf h n
  have hI := (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h₀)
    (ENNReal.ofReal_pos.mpr hc).ne').ne
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h₀
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (mul_nonneg hK hf),
    ENNReal.toReal_ofReal (mul_nonneg (normal_pos hs' t).le hY)] at h₁
  have he : Weak.Loss.kept (ghost G S hh) r (some a) none (Weak.target p 0 s) 0 0 =
      reach (ghost G S hh) r (some a) none (Weak.target p 0 s) := by
    rw [Weak.Loss.prior_end _ hr _ (fun h => h)]
    simp only [Weak.Loss.kept,Pi.zero_apply,le_refl,ite_true]
  have hA : p a ∉ box (2*s) := fun h' => ha (Critical.Cut.box_subset (by omega) h')
  have hz : Antitone (0 : (Option I → ℝ) → ℝ) := fun _ _ _ => le_rfl
  have hv := supply (S := S) (hh := hh) (d := 0) hr hs' ht hn (by omega) hw hn' hA hedge measurable_const hz 0
  rw [he] at hv
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (limit_pos hs' hn t).le,
    ENNReal.toReal_ofReal (show 0 ≤ penalty L by unfold penalty; positivity)] at h₂
  exact grid_price hβ ht hs' ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (income_ge hs' ht hn'' ENNReal.toReal_nonneg (le_mul_of_one_le_left ENNReal.toReal_nonneg one_le_two) h₂) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
