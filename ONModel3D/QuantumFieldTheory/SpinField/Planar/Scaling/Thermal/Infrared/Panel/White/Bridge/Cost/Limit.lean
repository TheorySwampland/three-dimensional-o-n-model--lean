module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Capture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two fixed panels and every possible pinned table fit in a
single eventual volume. Take the limit of the finite average along the
frequent bridge budget, without a separate subsequence per plan. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Scaling.Equator.Window Finset
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (misses observedSites mem_observedSites)
open Equator.Window.Bridge (panel Channel excess)
open scoped Topology Classical

variable {p A : ℝ}

private theorem average_limit {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ρ : ProbabilityMeasure Ω) (T : Ω → Finset Site)
    {β X : ℝ} (hβ : β ∈ Set.Icc (betaChi/2) betaChi) (hx : 0 < X)
    {L R : Ramp.Panel} (hd : Disjoint L.support R.support) :
    Tendsto (fun Λ : Finset Site => ∫ ω, excess (XY.freeLaw β Λ) X L.read
      (Ramp.truth (T ω)) R.read ∂ρ.toMeasure) atTop
      (𝓝 (∫ ω, Residue (XY.freeState β) X L R (T ω) ∂ρ.toMeasure)) := by
  simp only [integral_fintype Integrable.of_finite,Residue]
  exact tendsto_finsetSum _ fun ω _ =>
    (Limit.tendsto hβ hx hd (T ω)).const_smul _

private theorem empty_price {Λ : Finset Site} (X : ℝ) (x : ↥Λ) :
    (panel Limit.empty X (Limit.empty_subset Λ)).price x = 0 := by
  unfold Channel.price
  exact Finset.sum_eq_zero fun k _ => False.elim (notMem_empty _ k.1.property)

theorem limit (ht : Current.BoundedTwist) (hp : 3/2 < p) (hp' : p ≤ 2) (hA : 0 < A) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ (β : ℝ) (hβ : β ∈ Set.Icc (betaChi/2) betaChi) (r R : ℕ),
      R ≤ r → (∀ t ≤ R, NonGaussian.Charge.Regular (boxSum (XY.freeState β)) p A t) →
      ∀ {P Q : Finset Site} {L R' : Ramp.Panel} {M H W : ℝ}
        (_hm : 0 ≤ M) (_hl : L.Fits P M) (_hr : R'.Fits Q M)
        (_hh : 1 ≤ H) (_hw : 0 < W) (_hW : rate D C p R (6*M) β ≤ W)
        (_hd : ∀ x ∈ L.support, ∀ y ∈ R'.support, 2*(R:ℝ)+1 < dist x y)
        {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (ρ : ProbabilityMeasure Ω) (T : Ω → Finset Site)
        (_hv : ∀ ω, ∀ x ∈ L.support, ∀ y ∈ R'.support, ∀ z ∈ T ω,
          z ∉ move x (box R) ∧ z ∉ move y (box R))
        (b : Site → Site → ℝ)
        (_hb : ∃ᶠ Λ : Finset Site in atTop, ∀ x y : ↥Λ, x.val ∈ L.support → y.val ∈ R'.support →
          (∫ ω, (misses (freeGraph (Length.in_band hβ).1.le Λ) (observedSites Λ (T ω)) x y).toReal
            ∂ρ.toMeasure) ≤ b x.val y.val),
        let X := boxSum (XY.freeState β) r
        (∫ ω, Residue (XY.freeState β) X L R' (T ω) ∂ρ.toMeasure) ≤
          (M/X)^2 * 2 * ∑ x : ↥L.support, ∑ y : ↥R'.support,
            (H*W*b x.val y.val + W^2/H^6) := by
  obtain ⟨D,C,hD,hC,hu⟩ := pair ht hp hp' hA
  refine ⟨D,C,hD,hC,?_⟩
  intro β hβ r R hR hg P Q L R' M H W hm hl hr hh hw hW hd Ω _ _ _ ρ T hv b hb
  let X := boxSum (XY.freeState β) r
  have hx : 0 < X := Length.positive (Length.in_band hβ) r
  have hsep : Disjoint L.support R'.support := by
    refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
    have h := hd x h₁ x h₂
    rw [dist_self] at h
    exact h.not_ge (by positivity)
  refine le_of_tendsto_of_frequently (average_limit ρ T hβ hx hsep) ?_
  have hx' : ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ L.support, move x (box (R+1)) ⊆ Λ :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  have hz' : ∀ᶠ Λ : Finset Site in atTop, ∀ y ∈ R'.support, move y (box (R+1)) ⊆ Λ :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  have hs : ∀ᶠ Λ : Finset Site in atTop, ∀ ω, T ω ⊆ Λ :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  refine (hb.and_eventually (hx'.and (hz'.and (hs.and
    ((eventually_ge_atTop L.support).and (eventually_ge_atTop R'.support)))))).mono ?_
  rintro Λ ⟨hB,hX,hZ,hT,l,r'⟩
  let Y := panel Limit.empty X (Limit.empty_subset Λ)
  let g := freeGraph (Length.in_band hβ).1.le Λ
  have hy (i) : Y.price i ≤ 2*(M/X) := by
    rw [show Y.price i = 0 from empty_price X i]
    positivity
  have hpins ω := hu β hβ r R hR hg l r' Y (observedSites Λ (T ω))
    hm hl hr (fun i => Equator.Window.Bridge.panel_nonneg _ _ _ i) hy hh hw hW hX hZ
    (fun x h₁ y h₂ z hz => hv ω x h₁ y h₂ z.val ((mem_observedSites ..).mp hz)) hd
  have hsum := average ρ T l r' Y g hpins
  have he ω := Limit.finite (Length.in_band hβ).1.le (X := X) hsep (hT ω) l r'
  simp_rw [he]
  refine hsum.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_pos (zero_lt_one.trans_le hh) hw).le)
      le_rfl) (by positivity))
  exact hB _ _ x.property y.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost
end
