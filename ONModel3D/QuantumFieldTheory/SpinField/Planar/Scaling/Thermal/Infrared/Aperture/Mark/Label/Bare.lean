module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Bare

/-! A final layer with arbitrary sites at temperatures in the band.
The separated tuples use a single response. Coincidences are charged to
the whole trajectory, with the chosen terminal weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Relative Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (axial)
open Qualification (amplitude)
open Adaptive (lapse lapse_product_nonneg)
open Long.Cone.Order
open Long.Cone.Calm (bareCoef crossing lapse_whole sum_weight_coord collide onSet onSet_sum
  piece crowd measurable_stop_div measurable_crossing law_stop mass_stop)
open scoped ENNReal

/-- A local bound for a list of separated sites and one terminal vertex. -/
def Paired (θ : Length.Band) (m D : ℕ) (C : ℝ) {Λ : Finset Site}
    (q : ↥Λ → ℝ) (Pool : Set ↥Λ) (t : ↥Λ) (l : ℕ) (x : ℝ) : Prop :=
  ∀ {r : ↥Λ → ℝ} {w : List ↥Λ} {u : ↥Λ}, 0 ≤ r → r ≤ q → w.length = m → (∀ z ∈ w, z ∈ Pool) →
    Spaced (w.map Subtype.val) t.val (D*l) l →
    ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t ≤
      x * (C * (72 * amplitude (XY.freeState θ) (l/4))^(m-1) * axial (XY.freeState θ) l) *
        (w.map fun x => response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x).sum

/-- A local end has the price one. -/
theorem paired_local (m : ℕ) (hm : Odd m) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ θ : Length.Band, ∀ {Λ : Finset Site} (_ : (0:Site) ∈ Λ) {q : ↥Λ → ℝ}, q ≤ 1 →
      ∀ (t : ↥Λ) (l : ℕ), Paired θ m D C q Set.univ t l 1 := by
  obtain ⟨D,C,hD,hC,ht⟩ := Layer.plain_bound m
  refine ⟨D,C,hD,hC,fun θ Λ h0 q hq t l r w u hr hrq hw _ hs => ?_⟩
  rw [one_mul]
  exact ht θ h0 hr (hrq.trans hq) hw hm hs

open scoped Classical in
theorem bare (θ : Length.Band) (m : ℕ) {D : ℕ} {C : ℝ} (hD : 0 < D) (hC : 0 < C)
      {Λ : Finset Site} {q r : ↥Λ → ℝ} {Pool P : Set ↥Λ} {Ball : Finset ↥Λ} {u : ↥Λ}
      {τ : ↥Λ → ℝ≥0∞} {φ lam : ↥Λ → ℝ} {ω : ℝ} {l n ic nc : ℕ} {o : Site} (hlam : 0 ≤ lam)
      (hT : ∀ b, τ b ≠ 0 → Paired θ (m+2) D C q Pool b l (lam b)) (hPool : ∀ x ∈ P, x ∈ Pool) :
      0 ≤ r → r ≤ q → q ≤ 1 → 0 < l → 0 ≤ φ → 0 ≤ ω → (∀ x, φ x ≤ ω) → (∀ x ∈ P, x ∈ Ball) →
      (Finset.univ.filter (· ∈ P)).card ≤ n → D*l + 2*l ≤ 2^ic →
      (∀ y ∈ Ball, y.val ∈ block o (ic+nc)) →
      ∑ b, τ b * ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, P.indicator φ (t k)) *
          ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u b) ≤
        (∑ b, τ b * ENNReal.ofReal (lam b)) * (ENNReal.ofReal (bareCoef (XY.freeState θ) C ω m n l) *
            ∑ x ∈ Ball, ENNReal.ofReal (response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x)) +
          ENNReal.ofReal (ω^(m+2)) * ∑ b, τ b * ∫⁻ h, crossing q Ball o ic nc m (h 0)
            ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u b := by
  intro hr hrq hq hl hφ hω hφω hball hn hic hblock
  set G := freeGraph (Length.Newton.Contact.nonneg θ) Λ
  set A := Finset.univ.filter (· ∈ P)
  set a : ↥Λ → ℝ≥0∞ := fun x => if x ∈ A then 1 else 0
  set c := C * (72 * Qualification.amplitude (XY.freeState θ) (l/4))^(m+1) * axial (XY.freeState θ) l
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hC.le (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _))
    ((Length.Return.Active.band θ).axial_nonneg l)
  have hres (x : ↥Λ) : 0 ≤ response G r u x := response_nonneg ..
  have hw (x : ↥Λ) : 0 ≤ P.indicator φ x := Set.indicator_nonneg (fun y _ => hφ y) x
  have hint (b : ↥Λ) (t : Fin (m+2) → ↥Λ) : 0 ≤ ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
      ∂Marked.law G r u b := integral_nonneg fun h => lapse_product_nonneg r _ h
  have hb (b : ↥Λ) (hτb : τ b ≠ 0) : ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, P.indicator φ (t k)) *
      ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤
      ENNReal.ofReal (lam b) * (ENNReal.ofReal (bareCoef (XY.freeState θ) C ω m n l) *
        ∑ x ∈ Ball, ENNReal.ofReal (response G r u x)) + ENNReal.ofReal (ω^(m+2)) * ∫⁻ h, crossing q Ball o ic nc m (h 0) ∂Marked.law G r u b := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (Finset.prod_nonneg fun k _ => hw _) (hint b t)]
    set T := (Fintype.piFinset fun _ : Fin (m+2) => Ball).filter
      (fun t => ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*l) l)
    have hpt (t : Fin (m+2) → ↥Λ) : ENNReal.ofReal ((∏ k, P.indicator φ (t k)) *
        ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤
        ENNReal.ofReal (lam b) * (ENNReal.ofReal (ω^(m+2)*c)) * ∑ j, (∏ k, a (t k)) * ENNReal.ofReal (response G r u (t j)) +
          ENNReal.ofReal (ω^(m+2)) * (if t ∈ T then
            ∫⁻ h, ∏ j, ENNReal.ofReal (q (t j) - h 0 (t j)) ∂Marked.law G r u b else 0) := by
      by_cases hA : ∀ k, t k ∈ P
      · have hpr : ∏ k, P.indicator φ (t k) ≤ ω^(m+2) := by
          calc ∏ k, P.indicator φ (t k) ≤ ∏ _k : Fin (m+2), ω :=
                Finset.prod_le_prod₀ (fun k _ => hw _) fun k _ => by
                  rw [Set.indicator_of_mem (hA k)]; exact hφω _
            _ = ω^(m+2) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        have ha : ∏ k, a (t k) = 1 := Finset.prod_eq_one fun k _ => by
          simp only [a,A,Finset.mem_filter,Finset.mem_univ,true_and,hA k,ite_true]
        by_cases hs : Spaced (List.ofFn fun j => (t j).val) b.val (D*l) l
        · refine le_add_right ?_
          have hp := hT b hτb (w := List.ofFn t) (u := u) hr hrq List.length_ofFn (fun z hz => by
            obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
            exact hPool _ (hA k)) (by rw [List.map_ofFn]; exact hs)
          rw [show m+2-1 = m+1 by omega,List.map_ofFn,List.sum_ofFn] at hp
          simp only [Function.comp_def] at hp
          simp only [ha,one_mul]
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hres _,← ENNReal.ofReal_mul (hlam b),
            ← ENNReal.ofReal_mul (mul_nonneg (hlam b) (by positivity))]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul hpr hp (hint b t) (by positivity)).trans_eq (by ring))
        · refine le_add_left ?_
          have ht : t ∈ T := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => hball _ (hA k),hs⟩
          simp only [ht,ite_true]
          rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hw _)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpr) (lapse_whole G hr hrq hq u b t)
      · push Not at hA
        obtain ⟨k,hk⟩ := hA
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _),zero_mul,ENNReal.ofReal_zero]
        exact zero_le
    refine (Finset.sum_le_sum fun t _ => hpt t).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
    · rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [Finset.sum_comm]
      simp only [sum_weight_coord a (fun x => ENNReal.ofReal (response G r u x)),Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have h₁ : ∑ x, a x * ENNReal.ofReal (response G r u x) ≤ ∑ x ∈ Ball, ENNReal.ofReal (response G r u x) := by
        simp only [a,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => hball x (Finset.mem_filter.mp hx).2) fun _ _ _ => zero_le
      have h₂ : ∑ x, a x ≤ ENNReal.ofReal n := by
        simp only [a,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [ENNReal.ofReal_natCast]
        exact_mod_cast hn
      have h₃ : ((m+2:ℕ):ℝ≥0∞) = ENNReal.ofReal ((m:ℝ)+2) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      rw [h₃]
      calc _ ≤ ENNReal.ofReal (ω^(m+2)*c) * (ENNReal.ofReal ((m:ℝ)+2) *
            ((∑ x ∈ Ball, ENNReal.ofReal (response G r u x)) * (ENNReal.ofReal n)^(m+1))) := by gcongr
        _ = _ := by
          have e : ENNReal.ofReal (bareCoef (XY.freeState θ) C ω m n l) = ENNReal.ofReal (ω^(m+2)*c) *
              (ENNReal.ofReal ((m:ℝ)+2) * (ENNReal.ofReal n)^(m+1)) := by
            rw [← ENNReal.ofReal_pow (Nat.cast_nonneg _),← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            rfl
          rw [e]
          ring
    · rw [Finset.sum_ite_mem,Finset.univ_inter,← lintegral_finsetSum _ fun t _ =>
        Finset.measurable_prod _ fun k _ =>
          (show Measurable fun h : History ↥Λ => q (t k) - h 0 (t k) by fun_prop).ennreal_ofReal]
      refine lintegral_mono_ae ?_
      filter_upwards [Marked.law_bound G u b hr] with h hh
      exact collide (hh.2.trans hrq) hq hl hD hic hblock b (m+1)
  refine (Finset.sum_le_sum fun b _ => show _ ≤ τ b * (ENNReal.ofReal (lam b) *
    (ENNReal.ofReal (bareCoef (XY.freeState θ) C ω m n l) * ∑ x ∈ Ball, ENNReal.ofReal (response G r u x)) +
      ENNReal.ofReal (ω^(m+2)) * ∫⁻ h, crossing q Ball o ic nc m (h 0) ∂Marked.law G r u b) from by
    by_cases hτb : τ b = 0
    · rw [hτb,zero_mul,zero_mul]
    · exact mul_le_mul' le_rfl (hb b hτb)).trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun b _ => by ring) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

open Bridge.Chain.Marks (lag)
open scoped Classical

/-- The final arbitrary layer integrated over the marked path. -/
theorem bottom (θ : Length.Band) (m : ℕ) {D : ℕ} {C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∀ {Λ : Finset Site} {q : ↥Λ → ℝ}
      (_h0 : (0:Site) ∈ Λ) {Pool : Set ↥Λ} {σ τ : ↥Λ → ℝ≥0∞} {l : List (↥Λ → ℝ≥0∞)}
      {P : (↥Λ → ℝ) → Set ↥Λ} {Ball Pn : Finset ↥Λ} {φ lam : ↥Λ → ℝ} {ω ε : ℝ}
      {ℓ n ic' nc' : ℕ} {o : Site} {c : ℝ≥0∞}, 0 ≤ lam →
      (∀ b, τ b ≠ 0 → Paired θ (m+2) D C q Pool b ℓ (lam b)) → (∀ r, ∀ x ∈ P r, x ∈ Pool) →
      0 ≤ q → q ≤ 1 → Seen P → 0 < ℓ → 0 ≤ φ → 0 ≤ ω →
      (∀ x, φ x ≤ ω) → 0 < ε →
      (∀ r, ∀ x ∈ P r, x ∈ Ball) → Ball ⊆ Pn →
      D*ℓ + 2*ℓ ≤ 2^ic' → (∀ y ∈ Ball, y.val ∈ block o (ic'+nc')) → c ≠ 0 → c ≠ ⊤ →
      mass (freeGraph (Length.Newton.Contact.nonneg θ) Λ) σ l (fun u r => ∑ y, (P r).indicator
          (fun y => ENNReal.ofReal (φ y) * beat (freeGraph (Length.Newton.Contact.nonneg θ) Λ) τ u y r) y) q ≤
        ENNReal.ofReal ε * load (freeGraph (Length.Newton.Contact.nonneg θ) Λ) σ l τ q +
          ENNReal.ofReal (ε^(m+1))⁻¹ * ((∑ b, τ b * ENNReal.ofReal (lam b)) *
              (ENNReal.ofReal (bareCoef (XY.freeState θ) C ω m n ℓ) *
                  load (freeGraph (Length.Newton.Contact.nonneg θ) Λ) σ l (onSet Pn) q) +
            ENNReal.ofReal (ω^(m+2)) *
              final (freeGraph (Length.Newton.Contact.nonneg θ) Λ) σ l τ (crossing q Ball o ic' nc' m) q) +
          (c * mass (freeGraph (Length.Newton.Contact.nonneg θ) Λ) σ l
              (fun u r => crowd P n r * Long.Cone.Order.leg (freeGraph (Length.Newton.Contact.nonneg θ) Λ) τ u r) q +
            c⁻¹ * final (freeGraph (Length.Newton.Contact.nonneg θ) Λ) σ l τ
              (fun s => lag (fun y => ENNReal.ofReal (φ y)) q s *
                lag (fun y => ENNReal.ofReal (φ y)) q s) q) := by
  intro Λ q _h0 Pool σ τ l P Ball Pn φ lam ω ε ℓ n ic' nc' o c hlam hT hPool hq hq1 hP hℓ0
    hφ hω hφω hε hball hBP hic' hblock' hc hc'
  set G := freeGraph (Length.Newton.Contact.nonneg θ) Λ
  set X := crossing q Ball o ic' nc' m
  have hXm : Measurable X := measurable_crossing _ _ _ _ _ _
  set price := (∑ b, τ b * ENNReal.ofReal (lam b)) *
    ENNReal.ofReal (bareCoef (XY.freeState θ) C ω m n ℓ)
  let Φ : ↥Λ → Reading ↥Λ := fun u r => price * Long.Cone.Order.leg G (onSet Pn) u r +
    ENNReal.ofReal (ω^(m+2)) * (stop G τ (fun s => X s * Z G s) u r / Z G r)
  have hm₁ (u : ↥Λ) : Measurable fun r => price * Long.Cone.Order.leg G (onSet Pn) u r :=
    (measurable_leg G _ u).const_mul _
  have hm₂ (u : ↥Λ) : Measurable fun r => stop G τ (fun s => X s * Z G s) u r / Z G r :=
    measurable_stop_div G _ (hXm.mul (measurable_Z G)) u
  have hΦ (u : ↥Λ) : Measurable (Φ u) := (hm₁ u).add ((hm₂ u).const_mul _)
  have hpt (u : ↥Λ) (r : ↥Λ → ℝ) (hr : 0 ≤ r) (hrq : r ≤ q) (hn : Long.Cone.Calm.count P r ≤ n) :
      ∑ b, τ b * ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, (P r).indicator φ (t k)) *
        ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤ Φ u r := by
    refine (bare θ m hD hC (P := P r) (Ball := Ball) (u := u) (τ := τ) (ω := ω)
      (l := ℓ) (n := n) (ic := ic') (nc := nc') (o := o) hlam hT (hPool r) hr hrq hq1
      hℓ0 hφ hω hφω (hball r) hn hic' hblock').trans ?_
    refine add_le_add ?_ (mul_le_mul' le_rfl (le_of_eq (law_stop G hXm τ u r)))
    rw [mul_assoc]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    rw [Long.Cone.Order.leg,onSet_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hBP fun _ _ _ => zero_le
  have hmain := piece G (σ := σ) (l := l) hq hq1 hP n hφ hε (show 1 ≤ m+2 by omega) hΦ hpt hc hc'
  rw [show m+2-1 = m+1 by omega] at hmain
  have eΦ : mass G σ l Φ q = price * load G σ l (onSet Pn) q +
      ENNReal.ofReal (ω^(m+2)) * final G σ l τ X q := by
    simp only [Φ]
    rw [mass_add G hm₁,mass_scale G (measurable_leg G (onSet Pn)),mass_scale G hm₂,mass_stop G]
    rfl
  rw [eΦ] at hmain
  unfold price at hmain
  rw [mul_assoc (∑ b, τ b * ENNReal.ofReal (lam b))] at hmain
  exact hmain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
end
