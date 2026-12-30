module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Both costs of the stopped windows for one current center, with an
explicit constant in the number of levels and the comparison
constant, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Past

section

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics NonGaussian Qualification
open NonGaussian.Threshold (axial)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {ω : t.Ω U} {z : t.Stops U} {i : ℕ} {b : ↥(t.B U)}

theorem boundary_total (hz : z ∈ t.good ω i) (hb : b ∈ t.selected ω ∩ t.alive i z)
    (hi : i < t.f) (hf : step t.J ≤ tolerance t.α) :
    t.boundaryFee ω z i b ≤ i * (2 * N^(-(separation t.α / 2))) := by
  classical
  let A := Threshold.axial ν (max 1 (Scale.radius t.r N (t.height i - t.σ)))
  have hA : 0 < A := Row.axial_pos t.resolution.growth.free _
  let T (u : ℕ) (a : ↥(t.B U)) : Prop := (z a).val = u
  have hc := sum_cover (t.past ω z i b) (range i) T
    (F := fun a => t.strength (z a).val ^ 2 * A) (fun a _ => by positivity)
    (fun a ha => ⟨(z a).val, mem_range.mpr (past_mem t ha).2.2.2, rfl⟩)
  refine hc.trans ((sum_le_card_nsmul (range i) _ (2 * N^(-(separation t.α / 2)))
    fun u hu => ?_).trans (by rw [card_range, nsmul_eq_mul]))
  let S := (t.past ω z i b).filter (T u)
  rcases S.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · change ∑ a ∈ S, _ ≤ _
    rw [he, sum_empty]
    have := Real.rpow_pos_of_pos t.resolution.pos (-(separation t.α / 2))
    positivity
  obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
  have hg := past_level t hz hb hf h₁
  rw [show (z a).val = u from h₂] at hg
  have hs : S ⊆ t.nearby ω z u b (t.height (i+1)) := fun c hc => by
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hc
    have h := past_nearby t h₃
    rwa [show (z c).val = u from h₄] at h
  have hn := hz.single u (mem_range.mp hu).le b _
    ⟨height_nonneg t (i+1), le_rfl⟩
  have hq : 0 ≤ t.strength u ^ 2 * A := by positivity
  have hm : ∑ a ∈ S, t.strength (z a).val ^ 2 * A ≤ S.card • (t.strength u ^ 2 * A) :=
    sum_le_card_nsmul _ _ _ fun c hc => by
      rw [show (z c).val = u from (mem_filter.mp hc).2]
  refine hm.trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans hn) hq).trans
    (boundary_cost t hf hi hg)

theorem pair_total (hz : z ∈ t.good ω i) (hb : b ∈ t.selected ω ∩ t.alive i z)
    (hi : i < t.f) (hf : step t.J ≤ tolerance t.α) :
    t.pairFee ω z i b ≤
      (i * (i * (i + 2)) : ℝ) * (4 * t.C^2 * N^(-(separation t.α / 2))) := by
  classical
  let P := t.past ω z i b
  let G (p : ↥(t.B U) × ↥(t.B U)) : ℝ :=
    (t.strength (z p.1).val * t.strength (z p.2).val * Threshold.axial ν (t.reach ω z p.1 p.2))^2
  have hG (p) : 0 ≤ G p := sq_nonneg _
  have he : t.pairFee ω z i b = ∑ p ∈ (P ×ˢ P).filter fun p => p.1 ≠ p.2, G p := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter, filter_ne]
  let T (k : ℕ × ℕ × ℕ) := Cell t ω z i k.1 k.2.1 k.2.2
  let K := range i ×ˢ range i ×ˢ range (i+2)
  have hc := sum_cover ((P ×ˢ P).filter fun p => p.1 ≠ p.2) K T (F := G)
    (fun p _ => hG p) fun p hp => by
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
      obtain ⟨h₃, h₄⟩ := mem_product.mp h₁
      obtain ⟨l, hl, hq⟩ := band_exists t ω i p
      exact ⟨((z p.1).val, (z p.2).val, l), mem_product.mpr
        ⟨mem_range.mpr (past_mem t h₃).2.2.2, mem_product.mpr
          ⟨mem_range.mpr (past_mem t h₄).2.2.2, hl⟩⟩, h₂, rfl, rfl, hq⟩
  rw [he]
  refine hc.trans ((sum_le_card_nsmul K _ (4 * t.C^2 * N^(-(separation t.α / 2)))
    fun k hk => ?_).trans (le_of_eq ?_))
  · obtain ⟨-, h₁⟩ := mem_product.mp hk
    obtain ⟨-, h₂⟩ := mem_product.mp h₁
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hG p)
      (cell_sum t (u := k.1) (v := k.2.1) hz hb hi hf
        (by have := mem_range.mp h₂; omega : k.2.2 ≤ i+1))
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp h₃).1, h₄⟩
  · simp only [K, card_product, card_range, nsmul_eq_mul]
    push_cast
    rfl

theorem total (hz : z ∈ t.good ω i) (hb : b ∈ t.selected ω ∩ t.alive i z)
    (hi : i < t.f) (hf : step t.J ≤ tolerance t.α) :
    t.boundaryFee ω z i b + t.pairFee ω z i b ≤
      price t.C t.J * N^(-(separation t.α / 2)) := by
  have h₁ := boundary_total t hz hb hi hf
  have h₂ := pair_total t hz hb hi hf
  have hj : (i:ℝ) ≤ t.J := Nat.cast_le.mpr (hi.le.trans t.stop.index)
  have hN := Real.rpow_pos_of_pos t.resolution.pos (-(separation t.α / 2))
  have h₃ : (i * (i * (i + 2)) : ℝ) ≤ t.J * (t.J * (t.J + 2)) := by gcongr
  have h₄ := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2 * N^(-(separation t.α / 2)))
  have h₅ := mul_le_mul_of_nonneg_right h₃
    (by positivity : 0 ≤ 4 * t.C^2 * N^(-(separation t.α / 2)))
  unfold price
  linarith

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Filter Finset MeasureTheory Scale StatisticalMechanics

theorem past_bound {α C : ℝ} {J : ℕ} (ha : 0 < α) (ha' : α ≤ 1/8) (hc : 1 ≤ C)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) :
    ∀ᶠ N : ℝ in atTop, ∀ {β : ℝ} {ν : State} {R : ℕ} {U : Finset Site}
      (t : Grid β ν R N), t.α = α → t.C = C → t.J = J →
      ∀ (ω : t.Ω U) (i : ℕ), i < t.f →
      ∀ z ∈ t.good ω i, ∀ b ∈ t.selected ω ∩ t.alive i z,
        t.boundaryFee ω z i b + t.pairFee ω z i b ≤ N^(-(separation α / 8)) := by
  have _ := And.intro ha' (And.intro hc hh)
  have hs : 0 < separation α := by
    have h := margin_pos ha
    unfold separation
    linarith
  filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < 3 * separation α / 8)).eventually_ge_atTop
    (Past.price C J), eventually_gt_atTop 0] with N hp hn β ν R U t h₁ h₂ h₃ ω i hi z hz b hb
  have h := Past.total t hz hb hi (by rw [h₁, h₃]; exact hf)
  rw [h₁, h₂, h₃] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hn.le _)).trans (le_of_eq ?_))
  rw [← Real.rpow_add hn]
  congr 1
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
