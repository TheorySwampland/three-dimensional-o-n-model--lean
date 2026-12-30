module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Drift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-site differences in the letter space. For a function of the
spins outside a large box the difference at a central letter is
exponentially small, and so is that of the logarithmic weight minus the
mean of the inner logarithmic integral. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (region)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Real (exp)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

theorem lp_square {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℝ 2 μ) :
    ‖f‖^2 = ∫ x, |f x|^2 ∂μ := by
  rw [← lpNorm_power (Lp.aestronglyMeasurable f) two_pos,Lp.norm_def,toReal_eLpNorm]
  rfl

theorem expand_scale {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (S : Finset Site) (b : ℝ) (f : (↥S → A) → ℝ) :
    b • (Hilbert.tests p).expand S f = (Hilbert.tests p).expand S (fun y => b*f y) := by
  simp only [Meet.Reading.Tests.expand,Finset.smul_sum,mul_smul]

theorem root_difference {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L m n N : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ' : ℝ} (h : Reported ν p P κ δ'), δ' ≤ δ →
      ∀ {i : Site}, i ∈ box m → m+16 ≤ n → n ≤ N → ∀ (a : A) {Φ : (Site → A) → Ω → ℝ} {B b : ℝ},
      Local N Φ → (∀ w σ, |Φ w σ| ≤ B) →
      (∀ w σ τ, (∀ x ∉ region 0 L (domain n), σ x = τ x) → Φ w σ = Φ w τ) → |b| ≤ 1 →
      (∀ w σ, Φ (update w i a) σ - Φ w σ =
        b*(load P (update w i a) (domain n) σ - load P w (domain n) σ)) →
      ‖Layer.difference p i (b • whole p N -
        (Hilbert.sample p h.entries_pos).localize (box N) (h.vector Φ))‖ ≤
          C*(κ⁻¹)^2*(1+B)*(1+(n:ℝ))*exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨δ,hδ,C,hC,c,hc,hdrift⟩ := root_drift hν
  refine ⟨δ,hδ,2*Real.sqrt C,by positivity,c/2,by positivity,?_⟩
  intro A _ _ _ _ L m n N p P κ δ' h hδ' i hi hn hN a Φ B b hΦ hB hfar hb hs
  have hκ := h.positive
  have hiV : i ∈ domain n := Critical.Cut.box_subset (show m ≤ n-4 by omega) hi
  have hV : domain n ⊆ box N := Critical.Cut.box_subset (show n-4 ≤ N by omega)
  obtain ⟨hdi,hdb,hdm⟩ := hdrift h hδ' hi hn hN a
  let r := (box N).restrict (π := fun _ => A)
  let q (y : Word A N) : ℝ := b*Real.log (P.mass ν y) - mean P ν N Φ y
  let q' (y : Word A N) : ℝ := q (r (update (extend y) i a))
  let E := (Hilbert.tests p).expand (box N)
  have hq : b • whole p N - (Hilbert.sample p h.entries_pos).localize (box N) (h.vector Φ) = E q := by
    rw [h.localize_vector hΦ,whole,expand_scale,Meet.Reading.Tests.expand_sub]
    refine congrArg E (funext fun y => ?_)
    rw [Pi.sub_apply,← h.mass]
  have hr (w : Site → A) : r (update (extend (r w)) i a) = r (update w i a) := funext fun j => by
    change update (extend (r w)) i a j.val = update w i a j.val
    by_cases hj : j.val = i
    · rw [hj,update_self,update_self]
    · rw [update_of_ne hj,update_of_ne hj]
      exact dite_eq_left j.property
  have hz : Layer.difference p i (E q') = 0 := by
    refine difference_frozen a fun w => ?_
    change q (r (update (extend (r (update w i a))) i a)) = q (r (update (extend (r w)) i a))
    rw [hr,hr,update_idem]
  have hle : ‖Layer.difference p i (E q)‖ ≤ 2*‖E (q - q')‖ := by
    have h₁ : Layer.difference p i (E q) = Layer.difference p i (E (q - q')) := by
      have h₂ : E (q - q') = E q - E q' := ((Hilbert.tests p).expand_sub _ _ _).symm
      rw [h₂,map_sub,hz,sub_zero]
    rw [h₁]
    exact Layer.difference_bound i _
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => a) (Stress.Fixed.exterior 0))
  have hmean (w : Site → A) : mean P ν N Φ (r w) = ∫ σ, Φ w σ ∂P.posterior ν N (r w) := by
    have h₁ : Φ (extend (r w)) = Φ w := hΦ.letters fun j hj => dite_eq_left hj
    rw [mean,h₁]
  have hpoint (w : Site → A) : |q (r w) - q' (r w)| ≤ κ⁻¹*(1+B)*drift P ν N (domain n) i a w := by
    have h₁ := swap_difference hν hκ h.floor w a hiV hV (Φ := Φ) (B := B) (c := b)
      (fun w => ⟨hΦ.measurable w,hB w⟩) hfar hb (hs w)
    rw [abs_sub_comm] at h₁
    change |q (r w) - q (r (update (extend (r w)) i a))| ≤ _
    rw [hr]
    change |(b*Real.log (P.mass ν (r w)) - mean P ν N Φ (r w)) -
      (b*Real.log (P.mass ν (r (update w i a))) - mean P ν N Φ (r (update w i a)))| ≤ _
    rw [hmean,hmean]
    exact h₁
  have hsq : ‖E (q - q')‖^2 ≤ (Real.sqrt C*(κ⁻¹)^2*(1+B)*(1+(n:ℝ))*
      exp (-(c/2*((n:ℝ)-m))))^2 := by
    rw [lp_square]
    have he : (∫ w, |(E (q - q')) w|^2 ∂p.toMeasure) =
        ∫ w, |q (r w) - q' (r w)|^2 ∂p.toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [Meet.Terminal.evaluate_word p (box N) (q - q')] with w hw
      rw [hw]
      rfl
    have hu (w : Site → A) : |q (r w) - q' (r w)|^2 ≤
        (κ⁻¹)^3*(1+B)^2*drift P ν N (domain n) i a w := by
      have h₁ := hdb w
      have hκ₀ := inv_pos.mpr hκ
      calc
        _ ≤ (κ⁻¹*(1+B)*drift P ν N (domain n) i a w)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hpoint w) 2
        _ = (κ⁻¹)^2*(1+B)^2*drift P ν N (domain n) i a w*drift P ν N (domain n) i a w := by ring
        _ ≤ (κ⁻¹)^2*(1+B)^2*drift P ν N (domain n) i a w*κ⁻¹ :=
          mul_le_mul_of_nonneg_left h₁.2 (mul_nonneg (by positivity) h₁.1)
        _ = _ := by ring
    rw [he]
    refine (integral_mono_of_nonneg (.of_forall fun w => by positivity) (hdi.const_mul _)
      (.of_forall hu)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hdm (by have := inv_pos.mpr hκ; positivity)).trans_eq ?_
    have hexp : exp (-(c*((n:ℝ)-m))) = exp (-(c/2*((n:ℝ)-m)))^2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hexp]
    simp only [mul_pow,Real.sq_sqrt hC.le]
    ring
  have hnorm := (pow_le_pow_iff_left₀ (norm_nonneg _) (by
    have := inv_pos.mpr hκ
    positivity) two_ne_zero).mp hsq
  rw [hq]
  refine hle.trans ((mul_le_mul_of_nonneg_left hnorm zero_le_two).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
