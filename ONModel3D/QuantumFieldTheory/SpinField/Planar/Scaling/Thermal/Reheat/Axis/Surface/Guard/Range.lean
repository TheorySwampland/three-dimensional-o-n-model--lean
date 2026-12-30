module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Scale
import Mathlib.Tactic.Positivity

/-! Observations on scales large in lattice units and small in mass
units. All estimates use the actual spin law of the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open Equator.Arm.Opening.Guard (Flat spot Column)
open scoped Topology

def Eventual (P : Length.Band → ℝ → Prop) : Prop :=
  ∃ d > (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ β : Length.Band, r * Thermal.m β ≤ d → P β r

variable {P Q : Length.Band → ℝ → Prop}

theorem Eventual.along {ι : Type*} {l : Filter ι} {b : ι → Length.Band} {r : ι → ℝ}
    (h : Eventual P) (hr : Tendsto r l atTop)
    (hm : Tendsto (fun i => r i * Thermal.m (b i)) l (𝓝 0)) :
    ∀ᶠ i in l, P (b i) (r i) := by
  obtain ⟨d,hd,he⟩ := h
  filter_upwards [hr.eventually he,hm.eventually_le_const hd] with i hi hi'
  exact hi _ hi'

theorem Eventual.seq
    (h : ∀ (b : ℕ → Length.Band) (r : ℕ → ℝ), Tendsto r atTop atTop →
      Tendsto (fun i => r i * Thermal.m (b i)) atTop (𝓝 0) → ∀ᶠ i in atTop, P (b i) (r i)) :
    Eventual P := by
  by_contra hn
  have hb (i : ℕ) : ∃ (r : ℝ) (β : Length.Band), (i:ℝ)+1 ≤ r ∧
      r * Thermal.m β ≤ 1/((i:ℝ)+1) ∧ ¬ P β r := by
    by_contra! hm
    refine hn ⟨1/((i:ℝ)+1),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop ((i:ℝ)+1)] with r hr β hβ
    exact hm r β hr hβ
  choose r b hr hm hv using hb
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (hr i)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun i => r i * Thermal.m (b i)) atTop (𝓝 0) := by
    exact squeeze_zero (fun i => mul_nonneg
      ((by positivity : 0 ≤ (i:ℝ)+1).trans (hr i)) (m_nonneg (Length.in_band (b i).property)))
      hm tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (h b r ht hl).exists
  exact hv i hi

theorem Eventual.and (h : Eventual P) (k : Eventual Q) :
    Eventual (fun β r => P β r ∧ Q β r) := by
  obtain ⟨x,hx,h'⟩ := h
  obtain ⟨y,hy,k'⟩ := k
  refine ⟨min x y,lt_min hx hy,?_⟩
  filter_upwards [h',k'] with r hr hr' β hb
  exact ⟨hr β (le_min_iff.mp hb).1,hr' β (le_min_iff.mp hb).2⟩

theorem Eventual.scale (h : Eventual P) {c : ℝ} (hc : 0 < c) :
    Eventual (fun β r => P β (c*r)) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d/c,div_pos hd hc,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hc).eventually he] with r hr β hb
  exact hr β (by rw [mul_assoc]; exact (le_div_iff₀' hc).mp hb)

abbrev information (β : Length.Band) :=
  Detect.Displacement.Report.Layer.cmi β (XY.freeState β)

def Thin : Prop :=
  ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w > (0:ℝ), Eventual fun β r =>
    ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ P Q : Finset Site, Flat P →
      (∀ x ∈ P, spot ω x ∈ Column w r) → (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x-y‖) →
      information β ∅ P Q ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
