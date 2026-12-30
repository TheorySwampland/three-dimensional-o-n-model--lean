module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-site difference in the quadratic norm. Functions of the
spins outside a large box carry almost no central difference, and the
logarithmic weight agrees there with the inner logarithmic integral. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (region)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

theorem root_drift {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L m n N : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ' : ℝ}, Reported ν p P κ δ' → δ' ≤ δ →
      ∀ {i : Site}, i ∈ box m → m+16 ≤ n → n ≤ N → ∀ a : A,
      Integrable (drift P ν N (domain n) i a) p.toMeasure ∧
      (∀ w, 0 ≤ drift P ν N (domain n) i a w ∧ drift P ν N (domain n) i a w ≤ κ⁻¹) ∧
      (∫ w, drift P ν N (domain n) i a w ∂p.toMeasure) ≤
        κ⁻¹*(C*(1+(n:ℝ))^2*exp (-(c*((n:ℝ)-m)))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hnear⟩ := near hν
  refine ⟨δ,hδ,2*C,by positivity,c,hc,?_⟩
  intro A _ _ _ _ L m n N p P κ δ' h hδ' i hi hn hN a
  have hκ := h.positive
  have hiV : i ∈ domain n := Critical.Cut.box_subset (show m ≤ n-4 by omega) hi
  have hV : domain n ⊆ box N := Critical.Cut.box_subset (show n-4 ≤ N by omega)
  obtain ⟨Z,⟨BZ,hBZ⟩,_,hZm,hcmp⟩ := hnear (h.records n) hn
    fun v hv => (h.small n (by omega) v hv).trans hδ'
  let r (n : ℕ) := (box n).restrict (π := fun _ => A)
  let μ (w : Site → A) := P.posterior ν N (r N w)
  let g (w : Site → A) := seen P (domain n) i a w
  let x (w : Site → A) := P.mass ν (r N (update w i a)) / P.mass ν (r N w)
  let z (w : Site → A) := ∫ σ, Z (r n w,σ) ∂μ w
  have hx (w : Site → A) : x w = ∫ σ, g w σ ∂μ w := swap_ratio hν hκ h.floor w a hiV hV
  have hg (w : Site → A) (σ : Ω) := seen_bounds hκ h.floor w a hiV σ
  have hgi (w : Site → A) : Integrable (g w) (μ w) :=
    Integrable.of_bound (measurable_seen P _ i a w).aestronglyMeasurable κ⁻¹ (.of_forall fun σ => by
      rw [Real.norm_eq_abs,abs_of_pos (hκ.trans_le (hg w σ).1)]
      exact (hg w σ).2)
  have hZi (w : Site → A) : Integrable (fun σ => Z (r n w,σ)) (μ w) :=
    (hBZ.comp measurable_prodMk_left).integrable _
  have hpair (w : Site → A) (σ τ : Ω) : |g w σ - g w τ| ≤ κ⁻¹*(Z (r n w,σ) + Z (r n w,τ)) := by
    have ht := swap_test hκ h.floor i a w
    have h₁ := hcmp (r n w) σ τ (fun ξ => κ*swap P i a w ξ) ⟨ht.1.const_mul κ,fun ξ => by
      rw [abs_mul,abs_of_pos hκ,← mul_inv_cancel₀ hκ.ne']
      exact mul_le_mul_of_nonneg_left (ht.2 ξ) hκ.le⟩ fun ξ η hh => by
        dsimp only
        rw [swap_depends P hi a w hh]
    rw [integral_const_mul,integral_const_mul,← mul_sub,abs_mul,abs_of_pos hκ,
      seen_resample P w a hiV (Critical.Cut.box_subset (Nat.sub_le n 4)),
      seen_resample P w a hiV (Critical.Cut.box_subset (Nat.sub_le n 4))] at h₁
    rwa [inv_mul_eq_div,le_div_iff₀ hκ,mul_comm]
  have hfar (w : Site → A) (σ : Ω) : |g w σ - x w| ≤ κ⁻¹*(Z (r n w,σ) + z w) := by
    have he : g w σ - x w = ∫ τ, (g w σ - g w τ) ∂μ w := by
      rw [integral_sub (integrable_const _) (hgi w),integral_const,probReal_univ,one_smul,hx]
    have he' : κ⁻¹*(Z (r n w,σ) + z w) = ∫ τ, κ⁻¹*(Z (r n w,σ) + Z (r n w,τ)) ∂μ w := by
      rw [integral_const_mul,integral_add (integrable_const _) (hZi w),integral_const,probReal_univ,
        one_smul]
    rw [he,he']
    exact abs_integral_le_integral_abs.trans (integral_mono ((integrable_const _).sub (hgi w)).abs
      (((integrable_const _).add (hZi w)).const_mul _) (hpair w σ))
  have hdi (w : Site → A) : Integrable (fun σ => |g w σ - x w|) (μ w) :=
    ((hgi w).sub (integrable_const _)).abs
  have hdz (w : Site → A) : drift P ν N (domain n) i a w ≤ κ⁻¹*(2*z w) := by
    refine (integral_mono (hdi w) (((hZi w).add (integrable_const _)).const_mul _)
      (hfar w)).trans_eq ?_
    rw [integral_const_mul]
    refine congrArg (κ⁻¹*·) ((integral_add (hZi w) (integrable_const _)).trans ?_)
    rw [integral_const,probReal_univ,one_smul,two_mul]
  have hxb (w : Site → A) : κ ≤ x w ∧ x w ≤ κ⁻¹ := by
    rw [hx]
    constructor
    · exact le_trans (by rw [integral_const,probReal_univ,one_smul]) (integral_mono
        (integrable_const κ) (hgi w) fun σ => (hg w σ).1)
    · exact (integral_mono (hgi w) (integrable_const κ⁻¹) fun σ => (hg w σ).2).trans
        (by rw [integral_const,probReal_univ,one_smul])
  have hbd (w : Site → A) : 0 ≤ drift P ν N (domain n) i a w ∧
      drift P ν N (domain n) i a w ≤ κ⁻¹ := by
    refine ⟨integral_nonneg fun σ => abs_nonneg _,?_⟩
    refine (integral_mono (hdi w) (integrable_const κ⁻¹) fun σ => ?_).trans
      (by rw [integral_const,probReal_univ,one_smul])
    have h₁ := hg w σ
    have h₂ := hxb w
    exact abs_sub_le_iff.mpr ⟨by linarith only [h₁.2,h₂.1,hκ],by linarith only [h₁.1,h₂.2,hκ]⟩
  have hrm (n : ℕ) : Measurable (r n) := Finset.measurable_restrict _
  have hfin (f : Word A N → ℝ) : Integrable (fun w => f (r N w)) p.toMeasure :=
    (Integrable.of_finite (f := f) (μ := p.toMeasure.map (r N))).comp_measurable (hrm N)
  have hre (w : Site → A) : r n (extend (r N w)) = r n w :=
    funext fun i => dite_eq_left (Critical.Cut.box_subset hN i.property)
  have hzt : Test (fun q : Word A N × Ω => Z (r n (extend q.1),q.2)) BZ :=
    ⟨measurable_from_prod_countable_right fun y => hBZ.1.comp
      (measurable_prodMk_left (x := r n (extend y))),fun q => hBZ.2 _⟩
  have hzi : Integrable z p.toMeasure :=
    (hfin fun y => ∫ σ, Z (r n (extend y),σ) ∂P.posterior ν N y).congr (.of_forall fun w => by
      simp only [hre,z,μ])
  have hzm : (∫ w, z w ∂p.toMeasure) ≤ C*(1+(n:ℝ))^2*exp (-(c*((n:ℝ)-m))) := by
    have h₁ := h.expect hzt
    simp only [show ∀ w, r n (extend ((box N).restrict w)) = r n w from hre] at h₁
    refine h₁.trans_le ?_
    rw [h.integral hBZ]
    exact hZm
  have hreN (w : Site → A) : r N (extend (r N w)) = r N w := funext fun i => dite_eq_left i.property
  have hsame (w : Site → A) : drift P ν N (domain n) i a (extend (r N w)) =
      drift P ν N (domain n) i a w := by
    have h₁ : r N (update (extend (r N w)) i a) = r N (update w i a) := funext fun j => by
      change update (extend (r N w)) i a j.val = update w i a j.val
      by_cases hj : j.val = i
      · rw [hj,update_self,update_self]
      · rw [update_of_ne hj,update_of_ne hj]
        exact dite_eq_left j.property
    have h₂ (σ : Ω) : seen P (domain n) i a (extend (r N w)) σ = seen P (domain n) i a w σ := by
      have h₃ (j : Site) (hj : j ∈ domain n) : extend (r N w) j = w j := dite_eq_left (hV hj)
      refine congrArg exp (congrArg₂ (· - ·) (load_letters P (fun j hj => ?_) σ)
        (load_letters P h₃ σ))
      by_cases hi' : j = i
      · rw [hi',update_self,update_self]
      · rw [update_of_ne hi',update_of_ne hi',h₃ j hj]
    unfold drift
    change (∫ σ, |seen P (domain n) i a (extend (r N w)) σ - P.mass ν (r N (update (extend (r N w)) i a)) /
      P.mass ν (r N (extend (r N w)))| ∂P.posterior ν N (r N (extend (r N w)))) = _
    simp only [h₁,h₂,hreN]
    rfl
  have hint : Integrable (drift P ν N (domain n) i a) p.toMeasure :=
    (hfin fun y => drift P ν N (domain n) i a (extend y)).congr (.of_forall hsame)
  refine ⟨hint,hbd,(integral_mono hint ((hzi.const_mul 2).const_mul κ⁻¹) hdz).trans ?_⟩
  rw [integral_const_mul,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hκ).le
  exact (mul_le_mul_of_nonneg_left hzm zero_le_two).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
