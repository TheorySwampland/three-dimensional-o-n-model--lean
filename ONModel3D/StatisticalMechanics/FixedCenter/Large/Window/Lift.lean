module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Horizontal derivatives of spin functions along a fixed internal plane,
uniform-phase-diagram/center/smooth.md, lines 53–70. At one site the axis `a` of
the plane is rotated against every coordinate outside the plane. Weighting the
rotations by the outside coordinates gives the squared outside radius times
the derivative in the projected variable, with no singularity on the rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity
open PhaseDiagram.Length (pole_apply inner_pole)

variable {I : Type*} [DecidableEq I] {N : ℕ+} {i j a : Fin N} {t : I}
  {F G F' G' : (I → Spin N) → ℝ}

/-- The coordinates outside the plane of `i` and `j`. -/
def outside (i j : Fin N) : Finset (Fin N) := (Finset.univ.erase i).erase j

theorem mem_outside {c : Fin N} : c ∈ outside i j ↔ c ≠ i ∧ c ≠ j := by
  simp [outside, and_comm]

/-- The squared radius outside the plane. -/
def radius (i j : Fin N) (t : I) (σ : I → Spin N) : ℝ := 1 - (σ t).val i ^ 2 - (σ t).val j ^ 2

theorem sum_outside (hij : i ≠ j) (f : Fin N → ℝ) :
    ∑ c ∈ outside i j, f c = ∑ c, f c - f i - f j := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [outside, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj]
  ring

theorem card_outside (hij : i ≠ j) : ((outside i j).card : ℝ) = (N : ℕ) - 2 := by
  have h := sum_outside hij (fun _ : Fin N => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  ring

omit [DecidableEq I] in
theorem sum_outside_sq (hij : i ≠ j) (t : I) (σ : I → Spin N) :
    ∑ c ∈ outside i j, (σ t).val c ^ 2 = radius i j t σ := by
  have he := real_inner_self_eq_norm_sq (σ t).val
  rw [norm_eq_of_mem_sphere, one_pow, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at he
  simp only [star_trivial] at he
  rw [sum_outside hij, radius]
  simp only [← sq] at he
  rw [he]

omit [DecidableEq I] in
theorem radius_nonneg (hij : i ≠ j) (t : I) (σ : I → Spin N) : 0 ≤ radius i j t σ :=
  (sum_outside_sq hij t σ).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem radius_le_one (t : I) (σ : I → Spin N) : radius i j t σ ≤ 1 := by
  unfold radius
  linarith only [sq_nonneg ((σ t).val i), sq_nonneg ((σ t).val j)]

omit [DecidableEq I] in
theorem continuous_coord (t : I) (c : Fin N) : Continuous fun σ : I → Spin N => (σ t).val c :=
  (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply t))

omit [DecidableEq I] in
theorem continuous_radius (i j : Fin N) (t : I) : Continuous (radius i j t) :=
  (continuous_const.sub ((continuous_coord t i).pow 2)).sub ((continuous_coord t j).pow 2)

/-- `F'` is the derivative of `F` along the rotations of `a` against the
coordinates outside the plane, weighted by those coordinates. -/
def Lift (i j a : Fin N) (t : I) (F F' : (I → Spin N) → ℝ) : Prop :=
  ∃ D : Fin N → (I → Spin N) → ℝ, (∀ c, Continuous (D c)) ∧
    (∀ c ∈ outside i j, Changes c a (Pi.single t 1) F (D c)) ∧
      ∀ σ, F' σ = ∑ c ∈ outside i j, (σ t).val c * D c σ

namespace Lift

theorem congr (h : Lift i j a t F F') (he : ∀ σ, F' σ = G' σ) : Lift i j a t F G' := by
  obtain ⟨D, hc, hd, hs⟩ := h
  exact ⟨D, hc, hd, fun σ => (he σ).symm.trans (hs σ)⟩

theorem const (z : ℝ) : Lift i j a t (fun _ : I → Spin N => z) (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => continuous_const, fun _ _ t _ => hasDerivAt_const t z, fun σ => by simp⟩

theorem add (hf : Lift i j a t F F') (hg : Lift i j a t G G') :
    Lift i j a t (fun σ => F σ + G σ) (fun σ => F' σ + G' σ) := by
  obtain ⟨D, hc, hd, hs⟩ := hf
  obtain ⟨E, hc', hd', hs'⟩ := hg
  exact ⟨fun c σ => D c σ + E c σ, fun c => (hc c).add (hc' c),
    fun c hcm z σ => (hd c hcm z σ).add (hd' c hcm z σ), fun σ => by
      simp only [hs, hs', mul_add, Finset.sum_add_distrib]⟩

theorem mul (hF : Continuous F) (hG : Continuous G) (hf : Lift i j a t F F')
    (hg : Lift i j a t G G') :
    Lift i j a t (fun σ => F σ * G σ) (fun σ => F' σ * G σ + F σ * G' σ) := by
  obtain ⟨D, hc, hd, hs⟩ := hf
  obtain ⟨E, hc', hd', hs'⟩ := hg
  exact ⟨fun c σ => D c σ * G σ + F σ * E c σ,
    fun c => ((hc c).mul hG).add (hF.mul (hc' c)),
    fun c hcm z σ => (hd c hcm z σ).mul (hd' c hcm z σ), fun σ => by
      simp only [hs, hs', mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring⟩

theorem const_mul (z : ℝ) (hf : Lift i j a t F F') :
    Lift i j a t (fun σ => z * F σ) (fun σ => z * F' σ) := by
  obtain ⟨D, hc, hd, hs⟩ := hf
  exact ⟨fun c σ => z * D c σ, fun c => continuous_const.mul (hc c),
    fun c hcm y σ => (hd c hcm y σ).const_mul z, fun σ => by
      simp only [hs, Finset.mul_sum, mul_left_comm]⟩

theorem sub (hf : Lift i j a t F F') (hg : Lift i j a t G G') :
    Lift i j a t (fun σ => F σ - G σ) (fun σ => F' σ - G' σ) := by
  have h := hf.add (hg.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem comp {f f' : ℝ → ℝ} (hf : Lift i j a t F F')
    (hd : ∀ σ, HasDerivAt f (f' (F σ)) (F σ)) (hc : Continuous fun σ => f' (F σ)) :
    Lift i j a t (fun σ => f (F σ)) (fun σ => f' (F σ) * F' σ) := by
  obtain ⟨D, hcD, hD, hs⟩ := hf
  refine ⟨fun c σ => f' (F σ) * D c σ, fun c => hc.mul (hcD c),
    fun c hcm z σ => (hd _).comp z (hD c hcm z σ), fun σ => ?_⟩
  simp only [hs, Finset.mul_sum, mul_left_comm]

theorem inv (hF : Continuous F) (hf : Lift i j a t F F') (h : ∀ σ, F σ ≠ 0) :
    Lift i j a t (fun σ => (F σ)⁻¹) (fun σ => -F' σ * (F σ)⁻¹ ^ 2) := by
  have hg := hf.comp (f := Inv.inv) (f' := fun z => -(z^2)⁻¹)
    (fun σ => hasDerivAt_inv (h σ)) ((hF.pow 2).inv₀ fun σ => pow_ne_zero 2 (h σ)).neg
  exact hg.congr fun σ => by rw [inv_pow]; ring

theorem sum {κ : Type*} (S : Finset κ) {f f' : κ → (I → Spin N) → ℝ}
    (h : ∀ k ∈ S, Lift i j a t (f k) (f' k)) :
    Lift i j a t (fun σ => ∑ k ∈ S, f k σ) (fun σ => ∑ k ∈ S, f' k σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end Lift

theorem lift_other {s : I} (hs : s ≠ t) (b : Fin N) :
    Lift i j a t (fun σ => (σ s).val b) (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ => continuous_const, fun c _ z σ => ?_, fun σ => by simp⟩
  have h := hasDerivAt_turn_coord c a b (Pi.single t (1:ℝ)) z σ s
  simpa only [Pi.single_eq_of_ne hs, zero_mul] using h

theorem lift_self (hij : i ≠ j) (ha : a = i ∨ a = j) :
    Lift i j a t (fun σ => (σ t).val a) (radius i j t) := by
  refine ⟨fun c σ => (σ t).val c, fun c => continuous_coord t c, fun c hc z σ => ?_, fun σ => ?_⟩
  · have hca : c ≠ a := by
      rcases ha with rfl | rfl
      exacts [(mem_outside.mp hc).1, (mem_outside.mp hc).2]
    refine (hasDerivAt_turn_coord c a a (Pi.single t (1:ℝ)) z σ t).congr_deriv ?_
    simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, pole_apply, inner_pole, hca.symm]
  · simp only [← sum_outside_sq hij t σ, sq]

theorem lift_plane {b : Fin N} (hab : a ≠ b) (hb : b = i ∨ b = j) :
    Lift i j a t (fun σ => (σ t).val b) (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ => continuous_const, fun c hc z σ => ?_, fun σ => by simp⟩
  have hcb : c ≠ b := by
    rcases hb with rfl | rfl
    exacts [(mem_outside.mp hc).1, (mem_outside.mp hc).2]
  refine (hasDerivAt_turn_coord c a b (Pi.single t (1:ℝ)) z σ t).congr_deriv ?_
  simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, pole_apply, inner_pole,
    hab.symm, hcb.symm]

theorem lift_outside {b : Fin N} (hb : b ∈ outside i j) (ha : a = i ∨ a = j) :
    Lift i j a t (fun σ => (σ t).val b) (fun σ => -((σ t).val a * (σ t).val b)) := by
  classical
  have hba : b ≠ a := by
    rcases ha with rfl | rfl
    exacts [(mem_outside.mp hb).1, (mem_outside.mp hb).2]
  refine ⟨fun c σ => if c = b then -(σ t).val a else 0, fun c => ?_, fun c hc z σ => ?_,
    fun σ => ?_⟩
  · by_cases h : c = b
    · have hn : Continuous fun σ : I → Spin N => -(σ t).val a := (continuous_coord t a).neg
      simpa only [h, ite_true] using hn
    · simpa only [h, ite_false] using continuous_const
  · refine (hasDerivAt_turn_coord c a b (Pi.single t (1:ℝ)) z σ t).congr_deriv ?_
    by_cases h : c = b
    · subst c
      simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, pole_apply, inner_pole, hba]
    · simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, pole_apply, inner_pole, hba,
        h, Ne.symm h]
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hb, ite_true]
    ring

variable [Fintype I]

/-- Integration by parts for the weighted rotations. -/
theorem mean_lift (hij : i ≠ j) (ha : a = i ∨ a = j) {H H' : (I → Spin N) → ℝ}
    (hH : Continuous H) (hF : Continuous F) (hh : Lift i j a t H H') (hf : Lift i j a t F F') :
    mean H (fun σ => F' σ + F σ * H' σ) =
      ((N : ℕ) - 2) * mean H (fun σ => (σ t).val a * F σ) := by
  obtain ⟨D, hc, hd, hs⟩ := hf
  obtain ⟨E, hc', hd', hs'⟩ := hh
  have hx (c) : Continuous fun σ : I → Spin N => (σ t).val c := continuous_coord t c
  have hv (c) (hcm : c ∈ outside i j) : mean H (fun σ => (σ t).val c * D c σ +
      (σ t).val c * F σ * E c σ) = mean H (fun σ => (σ t).val a * F σ) := by
    have hca : c ≠ a := by
      rcases ha with rfl | rfl
      exacts [(mem_outside.mp hcm).1, (mem_outside.mp hcm).2]
    have hco : Changes c a (Pi.single t 1) (fun σ : I → Spin N => (σ t).val c)
        (fun σ => -(σ t).val a) := fun z σ => by
      refine (hasDerivAt_turn_coord c a c (Pi.single t (1:ℝ)) z σ t).congr_deriv ?_
      simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, pole_apply, inner_pole, hca]
    have h := variation (a := c) (j := a) (r := Pi.single t 1) (H := H) (D := E c)
      (F := fun σ => (σ t).val c * F σ) (G := fun σ => -(σ t).val a * F σ + (σ t).val c * D c σ)
      hH (hc' c) ((hx c).mul hF) (((hx a).neg.mul hF).add ((hx c).mul (hc c))) (hd' c hcm)
      (fun z σ => (hco z σ).mul (hd c hcm z σ))
    rw [mean_add H (F := fun σ => -(σ t).val a * F σ) (G := fun σ => (σ t).val c * D c σ)
      ((hx a).neg.mul hF) ((hx c).mul (hc c)) hH] at h
    simp only [neg_mul, mean_neg] at h
    rw [mean_add H (F := fun σ => (σ t).val c * D c σ) (G := fun σ => (σ t).val c * F σ * E c σ)
      ((hx c).mul (hc c)) (((hx c).mul hF).mul (hc' c)) hH]
    linarith only [h]
  have he : mean H (fun σ => F' σ + F σ * H' σ) =
      ∑ c ∈ outside i j, mean H (fun σ => (σ t).val c * D c σ + (σ t).val c * F σ * E c σ) := by
    have hi : ∀ c ∈ outside i j, Integrable (fun σ => ((σ t).val c * D c σ +
        (σ t).val c * F σ * E c σ) * Real.exp (H σ)) (prior I N) := fun c _ =>
      ((((hx c).mul (hc c)).add (((hx c).mul hF).mul (hc' c))).mul
        hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [mean, ← Finset.sum_div]
    rw [← integral_finsetSum _ hi]
    congr 1
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [hs, hs', ← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, card_outside hij]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
