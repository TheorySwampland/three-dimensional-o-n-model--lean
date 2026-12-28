module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Column
import Mathlib.Tactic.Linarith

/-! An upper bound for the integrals of the finite secants on each
compact orbit segment gives local integrability of the limiting speed.
The global bound on the profile comes instead from diagonal readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology ENNReal

open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {P : FieldLaw 2}
  {C : ℝ} {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ} {f : ℝ → ℝ}

/-- Only sufficiently fine fixed angles and, for each such angle,
sufficiently late diagonal observations have to satisfy the bound. -/
def Diagonal (V : ℕ → ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ᶠ s in atTop, |V k s s| ≤ C

theorem Reads.bound (h : Reads V t f) (ht : Tendsto t atTop atTop)
    (hd : Diagonal V C) (s : ℝ) : |f s| ≤ C := by
  by_contra! hbad
  have he := sub_pos.mpr hbad
  obtain ⟨k, hk, hlim⟩ := (hd.and (h |s| _ he)).exists
  obtain ⟨j, hj, hv⟩ := (((tendsto_atTop_add_const_right atTop s ht).eventually hk).and
    hlim).exists
  have hm := hv s s le_rfl le_rfl
  rw [add_self_div_two] at hm
  have hh := abs_sub_abs_le_abs_sub (f s) (V k (t j + s) (t j + s))
  rw [abs_sub_comm] at hh
  change |V k (t j + s) (t j + s)| ≤ C at hj
  linarith only [hm, hj, hh]

namespace Secant

variable (H : Secant ν S p δ)

/-- The integral ceiling can depend on the field and the compact
interval. A lower bound follows from the first secant by monotonicity. -/
def Budget : Prop :=
  ∀ P ∈ clusterLaws ν S p, ∀ a b : ℝ, ∃ M : ℝ, ∀ n,
    (∫ s in uIcc a b, H.field n (Orbit.timeAct p s P)) ≤ M

/-- On each compact time interval the extended slope is integrable,
so the positive replacement at infinity is confined to a null set. -/
theorem finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : H.Budget) (hP : P ∈ clusterLaws ν S p) (a b : ℝ) :
    (∀ᵐ s ∂volume.restrict (uIcc a b), slope H.field (Orbit.timeAct p s P) ≠ ∞) ∧
      IntegrableOn (fun s => (slope H.field (Orbit.timeAct p s P)).toReal) (uIcc a b) := by
  let ρ := volume.restrict (uIcc a b)
  let g n s := H.field n (Orbit.timeAct p s P)
  let G n s := ENNReal.ofReal (g n s)
  let F s := slope H.field (Orbit.timeAct p s P)
  have hm (s : ℝ) := Orbit.timeAct_mem hν hS hp hP s
  have hc (n : ℕ) : Continuous (g n) := (H.continuous_field hν hS hp n).comp_continuous
    (Orbit.continuous_timeAct hν hS hp hP) hm
  have hi (n : ℕ) : Integrable (g n) ρ :=
    (hc n).continuousOn.integrableOn_compact isCompact_uIcc
  have hG (n : ℕ) : Measurable (G n) := (hc n).measurable.ennreal_ofReal
  have hF : Measurable F := Measurable.iSup hG
  have ho : Monotone G := fun _ _ hj s => ENNReal.ofReal_le_ofReal (H.order _ (hm s) hj)
  obtain ⟨M, hM⟩ := h P hP a b
  have hl : (∫⁻ s, F s ∂ρ) ≠ ∞ := by
    apply ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := M - (∫ s, g 0 s ∂ρ) + ∫ s, |g 0 s| ∂ρ))
    rw [show (∫⁻ s, F s ∂ρ) = ⨆ n, ∫⁻ s, G n s ∂ρ from lintegral_iSup hG ho]
    refine iSup_le fun n => ?_
    let w s := g n s - g 0 s + |g 0 s|
    have hiw : Integrable w ρ := ((hi n).sub (hi 0)).add (hi 0).abs
    have hpw (s : ℝ) : 0 ≤ w s :=
      add_nonneg (sub_nonneg.mpr (H.order _ (hm s) (Nat.zero_le n))) (abs_nonneg _)
    have hle (s : ℝ) : g n s ≤ w s := by
      unfold w
      linarith only [le_abs_self (g 0 s)]
    refine (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hle s)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hiw (.of_forall hpw)]
    unfold w
    have hs : Integrable (fun s => g n s - g 0 s) ρ := (hi n).sub (hi 0)
    rw [integral_add hs (hi 0).abs, integral_sub (hi n) (hi 0)]
    exact ENNReal.ofReal_le_ofReal (add_le_add (sub_le_sub (hM n) le_rfl) le_rfl)
  exact ⟨(ae_lt_top hF hl).mono fun _ hs => hs.ne,
    integrable_toReal_of_lintegral_ne_top hF.aemeasurable hl⟩

theorem ae_value (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : H.Budget) (hP : P ∈ clusterLaws ν S p) (a b : ℝ) :
    ∀ᵐ s ∂volume.restrict (uIcc a b),
      δ (Orbit.timeAct p s P) = (slope H.field (Orbit.timeAct p s P)).toReal ∧
      Tendsto (fun n => H.field n (Orbit.timeAct p s P)) atTop (𝓝 (δ (Orbit.timeAct p s P))) := by
  filter_upwards [(H.finite hν hS hp h hP a b).1] with s hs
  have hm := Orbit.timeAct_mem hν hS hp hP s
  exact ⟨(H.value _ hm).trans (ite_eq_right hs), H.tendsto_finite hm hs⟩

theorem interval (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : H.Budget) (hP : P ∈ clusterLaws ν S p) (a b : ℝ) :
    IntervalIntegrable (speed (Orbit.timeAct p) δ P) volume a b := by
  have hi : IntegrableOn (fun s => δ (Orbit.timeAct p s P)) (uIcc a b) :=
    (H.finite hν hS hp h hP a b).2.congr
      ((H.ae_value hν hS hp h hP a b).mono fun _ hv => hv.1.symm)
  exact hi.intervalIntegrable.const_mul _

end Secant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
