module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Precision
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A wall is sampled at the temperature of the finite Gibbs kernel.
Every radius appearing in the posterior bound lies in the calibrated window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched

open Scaling.Equator Window Finset
open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Window.Prediction
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont continuous_splice free_density)
open Thermal.Dose (arm arm_charge arm_translate)
open Window.Bridge Window.Bridge.High
open scoped InnerProductSpace

variable {Λ : Finset Site} {β C ν E : ℝ} {G : ℕ → ℝ} {R n : ℕ} {x : ↥Λ}
    {ι : Type} [Fintype ι]

private theorem site_bound {U : Finset Site} {x : Site} (hβ : β ∈ Set.Icc 0 betaChi) (hx : x ∈ U) (i : Fin 2)
    (σ : SpinConfiguration 2) : |resample β U (siteTest x i) σ| ≤ arm β U x := by
  let a : ↥U := ⟨x,hx⟩
  let e : Spin 2 := ⟨EuclideanSpace.single i 1, by
    rw [Metric.mem_sphere,dist_zero_right]
    erw [EuclideanSpace.single,PiLp.norm_single,norm_one]⟩
  let p := XY.evaluation a
  let μ := updateLaw β U σ
  have he : siteTest x i = observe (XY.chargeTest p (XY.point e)⁻¹) := by
    ext τ
    change (τ x).val i = XY.re (XY.point (τ x) * (XY.point e)⁻¹)
    rw [← div_eq_mul_inv, ← XY.inner_eq]
    simp only [e]
    erw [EuclideanSpace.inner_single_right]
    simp
  obtain ⟨u,hu⟩ := XY.exists_align (XY.moment μ p)
  rw [he,← integral_updateLaw,arm_charge β a]
  change |readings μ (observe (XY.chargeTest p (XY.point e)⁻¹))| ≤ _
  calc
    _ ≤ ‖XY.moment μ p‖ := by
      rw [XY.readings_charge]
      simpa only [norm_mul, Circle.norm_coe, mul_one] using
        Complex.abs_re_le_norm (XY.moment μ p * (((XY.point e)⁻¹ : Circle) : ℂ))
    _ = readings μ (observe (XY.chargeTest p u)) := by
      rw [XY.readings_charge, hu, Complex.ofReal_re]
    _ ≤ _ := by
      simp only [μ, readings, XY.plusLaw, integral_updateLaw]
      exact XY.resample_charge_le hβ.1 le_rfl (Finset.Subset.refl U) p u σ

variable (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ) in
private theorem spin_pins {U : Finset Site} (hD : ∀ y ∈ D, y.val ∉ U) :
    Pins U (fun η => splice D η ξ) where
  cont := (continuous_splice D).comp (continuous_id.prodMk continuous_const)
  inside η y hy := by
    have hx : y ∉ D := fun hz => hD y hz hy
    simp [splice,hx]
  outside η τ he y hy := by
    by_cases h : y ∈ D <;> simp [splice,h,he y hy]

private theorem wall (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hβ : β ∈ Set.Icc 0 betaChi) {G : ℕ → ℝ} {x : ↥Λ} {r : ℕ}
    (hG : arm β (box r) 0 ≤ G r)
    (hn : move x.val (box (r+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box r)) :
    (frame A D ξ).Wall (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure G x r := by
  intro i
  let T := frame A D ξ
  let U := move x.val (box r)
  let F := siteTest x.val i
  let P := fun η => splice D η ξ
  let Z := fun η => fillRegion Λ XY.aligned (P η)
  let V := fun η => resample β U F (Z η)
  have hx : x.val ∈ U := gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))
  have hs : neighborhood U ⊆ Λ := (surround _ _).trans hn
  have hp : Pins U P := spin_pins D ξ hD
  have hv : Test V (G r) := by
    refine ⟨((continuous_resample β U F).comp ((continuous_fill Λ XY.aligned).comp hp.cont)).measurable,
      fun η => ?_⟩
    exact (site_bound hβ hx i (Z η)).trans ((arm_translate β (box r) x.val).le.trans hG)
  refine ⟨V,hv,?_,?_⟩
  · intro σ τ h
    apply site_local β hx i
    intro y hy
    have hm := hs hy
    have ht : σ ⟨y,hm⟩ = τ ⟨y,hm⟩ := h ⟨y,hm⟩ (gap_le.mpr (surround _ _ hy))
    change fillRegion Λ XY.aligned (P σ) y = fillRegion Λ XY.aligned (P τ) y
    simp [fillRegion,hm,P,splice,ht]
  intro Y B hy he
  have hh := Pins.centered β hs F hp hy fun σ τ h =>
    he σ τ (fun y hxy => h y (fun hu => (not_le_of_gt hxy) (gap_le.mpr hu)))
  have hF (η) : F (Z η) = T.spin x i η := by
    change (fillRegion Λ XY.aligned (P η) x.val).val i = (P η x).val i
    simp [fillRegion]
  let μ := (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure
  apply sub_eq_zero.mp
  rw [← integral_sub ((T.test x i).mul hy |>.integrable μ)
    ((hv.mul hy).integrable μ),Bridge.integral_hidden]
  simp only [free_density]
  apply div_eq_zero_iff.mpr
  left
  refine Eq.trans ?_ hh
  change (∫ η, (T.spin x i η * Y η - V η * Y η) * weight β Λ 0 (P η) ∂reference 2 Λ) = _
  apply integral_congr_ae
  filter_upwards with η
  change (T.spin x i η * Y η - V η * Y η) * weight β Λ 0 (P η) =
    ((F (Z η)- V η) * weight β Λ 0 (P η)) * Y η
  rw [hF]
  ring


variable {A : Channel ↥Λ ι} in
private theorem individual (h : Profile G C ν)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (k : ι) {r : ℕ} (hr : r ≤ R) :
    A.amp k ≤ 1 ∧ A.amp k ≤ G r := by
  have hh : A.amp k^2 ≤ Profile.precision G C ν R :=
    (single_le_sum (s := univ.filter (fun j => A.atSite j = A.atSite k))
      (f := fun j => A.amp j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_filter.mpr ⟨mem_univ k, rfl⟩)).trans (hs (A.atSite k))
  exact ⟨(le_abs_self _).trans (abs_le_one_iff_mul_self_le_one.mpr
      ((sq _).symm.le.trans (hh.trans (h.precision_le_one R)))),
    (le_abs_self _).trans (le_of_sq_le_sq (by rw [sq_abs]; exact hh.trans (h.precision_cap hr)) (h.pos _).le)⟩

variable {A : Channel ↥Λ ι} in
private theorem collect (h : Profile G C ν)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (z : Site) :
    ∑ k ∈ univ.filter (fun k => (A.atSite k).val = z), A.amp k^2 ≤ Profile.precision G C ν R := by
  by_cases hz : z ∈ Λ
  · simpa only [Subtype.ext_iff] using hs ⟨z,hz⟩
  have he : ∀ k, (A.atSite k).val ≠ z := fun k h => hz (h ▸ (A.atSite k).property)
  simpa [he] using (h.precision_pos R).le

private theorem budget (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, t ≤ R → arm β (box t) 0 ≤ G t)
    (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) :
    (frame A D ξ).Budget (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure G (4*C) x R where
  one := by linarith only [h.one]
  initial := h.initial
  pos t _ := h.pos t
  bound t _ := h.half t
  wall y t ht := by
    change gap x.val y.val + t ≤ R at ht
    exact Matched.wall A D ξ hβ (ha t (by omega)) ((move_inside (by omega : gap x.val y.val + (t+1) ≤ R+1)).trans hn)
      (fun z hz h' => hD z hz (move_inside ht h'))
  amp y t ht k hk := by
    have hh := individual h hs k (r := (frame A D ξ).d y ((frame A D ξ).site k)/4)
      (by omega)
    exact ⟨hA k,hh⟩
  charge y t ht := by
    have he := h.charge (h.precision_pos R).le (collect h hs) y.val t
    exact (mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one price_nonneg)).trans
      (h.spent (by omega : t ≤ R))

private theorem ready (hn : 0 < n) (he : Even n) (hβ : β ∈ Set.Icc 0 betaChi)
    (h : Profile G C ν) (ha : ∀ t : ℕ, t ≤ R → arm β (box t) 0 ≤ G t)
    (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hx : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i, (1+tariff n) * A.price i ≤ Profile.precision G C ν R) :
    Ready n (frame A D ξ) (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure G (4*C) x R := by
  have ht := tariff_nonneg n
  have hs' (i) : A.price i ≤ Profile.precision G C ν R :=
    (le_mul_of_one_le_left (A.price_nonneg i) (le_add_of_nonneg_right ht)).trans (hs i)
  refine ⟨Matched.budget hβ h ha A D ξ hx hD hA hs',hn,he,?_⟩
  let t := Real.sqrt (1+tariff n)
  have ht' : t^2 = 1+tariff n := Real.sq_sqrt (by positivity)
  have hw (i) : (A.scale t).price i ≤ Profile.precision G C ν R := by
    rw [Channel.price_scale,ht']
    exact hs i
  have hb := Matched.budget hβ h ha (A.scale t) D ξ hx hD
    (fun k => mul_nonneg (Real.sqrt_nonneg _) (hA k)) hw
  intro y r hr
  have hh := hb.charge y r hr
  simp only [cost_scale,← Finset.mul_sum,ht'] at hh
  have hf : 0 ≤ ∑ k, (frame A D ξ).cost G y r k :=
    Finset.sum_nonneg fun _ _ => Frame.cost_nonneg ..
  refine le_trans ?_ hh
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hf
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right price_nonneg))

private theorem radius (h : Profile G C ν) (n R : ℕ) (E : ℝ) :
    ∃ s : ℕ, s ≤ R ∧
      (s = 0 ∨ ((1+tariff n)*E) / (((R:ℝ)+1)^3 * G R^2) ≤ Profile.precision G C ν s) ∧
      G s ≤ C * shrink n C ν E * G R := by
  obtain ⟨s,hsR,hp,hcost⟩ :=
    choose_radius R (E := ((1+tariff n)*E)*C^2) h.tolerance_pos
  refine ⟨s,hsR,hp.imp_right (h.room hsR),?_⟩
  have hC := zero_lt_one.trans_le h.one
  have hG := h.pos R
  have hd := shrink_pos n C ν E
  refine le_of_pow_le_pow_left₀ (n := 16) (by decide) (by positivity) ?_
  have ht : (shrink n C ν E)^16 =
      (8*(1+(((1+tariff n)*E)*C^2 / Profile.tolerance C ν)^2))^4 := by
    rw [show (16:ℕ) = 2*2*4 by decide,pow_mul,pow_mul,shrink,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  rw [mul_pow,mul_pow,ht]
  exact (h.sixteen hsR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity))

theorem at_precision (hn : 0 < n) (he : Even n) (hβ : β ∈ Set.Icc 0 betaChi)
    (h : Profile G C ν) (ha : ∀ t : ℕ, t ≤ R → arm β (box t) 0 ≤ G t)
    (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hx : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i, A.price i ≤ E / (((R:ℝ)+1)^3 * G R^2)) (i : Fin 2) :
    moment (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) n ≤ (4*C*C*shrink n C ν E * G R)^n := by
  obtain ⟨s,hsR,hp,hcost⟩ := radius h n R E
  have hb : moment (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) n ≤ (4*C*G s)^n := by
    rcases hp with h0|hp
    · rw [h0]
      refine ((frame A D ξ).test x i |>.moment_le _ (A.input_cont D ξ).measurable n).trans ?_
      exact pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h.one) h.initial) n
    have hn' : move x.val (box (s+1)) ⊆ Λ :=
      (move_inside (by rw [gap_self]; omega : gap x.val x.val + (s+1) ≤ R+1)).trans hx
    have ht : move x.val (box s) ⊆ move x.val (box R) :=
      move_inside (by rw [gap_self]; omega)
    have hs' : ∀ j, (1+tariff n) * A.price j ≤ Profile.precision G C ν s := by
      intro j
      rw [mul_div_assoc] at hp
      exact (mul_le_mul_of_nonneg_left (hs j) (add_nonneg zero_le_one (tariff_nonneg n))).trans hp
    have hh := (Matched.ready hn he hβ h (fun t ht => ha t (ht.trans hsR)) A D ξ hn' (fun y hy hy' => hD y hy (ht hy')) hA hs').single Finset.univ i
    rw [table_eq] at hh
    exact hh
  have hC := zero_lt_one.trans_le h.one
  have hG := h.pos s
  refine hb.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  exact (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 4*C)).trans_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched
