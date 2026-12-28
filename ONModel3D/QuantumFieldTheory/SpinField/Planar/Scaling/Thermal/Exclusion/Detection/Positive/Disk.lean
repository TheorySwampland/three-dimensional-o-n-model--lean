module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Normalize

/-! Select and normalize true near and far sources, starting from
signed operators and their thermal vacuum vectors. A positive
charged state is projected onto the unit ground vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Selection.Threshold (Fiber)
open Mixing (Resolution SimpleBottom)
open Delete
open scoped InnerProductSpace Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ} {a : κ → ℝ}
  {P : Fiber} {χ ψ : P.Charge}

/-- A charged disk and its signed lattice realizations at small
fixed widths. The resolution is common to all these widths. -/
structure Disk (P : Fiber) (χ : P.Charge) (l : Filter ι) (m : Filter κ)
    (N : ι → ℕ) (a : κ → ℝ) where
  x : Resolution P
  charge : P.project χ (x.state 0) = x.state 0
  positive : x.state 0 ∈ P.positive
  nonzero : x.state 0 ≠ 0
  realization : ∀ᶠ j in m, ∃ b : Board l N (a j), b.VacuumLimit x

/-- The measured radial vector has unit bottom coefficient. -/
structure Point (P : Fiber) (χ : P.Charge) (l : Filter ι) (m : Filter κ)
    (N : ι → ℕ) (a : κ → ℝ) (x : Resolution P) (K : Family N a) (M : ℝ) : Prop where
  charge : P.project χ (x.state 0) = x.state 0
  bottom : x.mode (P.bottom χ) = P.ground χ
  bound : ‖x.state 0‖ ≤ M
  records : ∀ᶠ j in m, Board.Records l N (a j) x (K j) M

variable {x : Resolution P} {K : Family N a} {M : ℝ}

theorem Point.limit (h : Point P χ l m N a x K M) :
    Tendsto (fun k => (((2:ℝ)^k)^(P.bottom χ)) • x.state k) atTop
      (𝓝 (P.ground χ)) := by
  rw [← h.bottom]
  exact ground_limit (x.component h.charge)

theorem Point.preparation (h : Point P χ l m N a x K M) (hd : 0 ≤ P.bottom χ) :
    Preparation P χ l m N a K M :=
  ⟨h.records.mono fun _ hj => hj.1.mono fun _ hi => hi.1,
   h.records.mono fun _ hj => hj.expansion h.charge hd h.bound⟩

theorem Point.mono (h : Point P χ l m N a x K M) {B : ℝ} (hb : M ≤ B) :
    Point P χ l m N a x K B := by
  refine ⟨h.charge,h.bottom,h.bound.trans hb,?_⟩
  filter_upwards [h.records] with j hj
  refine ⟨?_,hj.2⟩
  filter_upwards [hj.1] with i hi
  exact ⟨fun f hf => (hi.1 f hf).trans
    (mul_le_mul_of_nonneg_right hb (integral_nonneg fun _ => mul_self_nonneg _)),hi.2⟩

theorem Disk.point (d : Disk P χ l m N a) (hs : SimpleBottom P χ)
    (hn : Tendsto N l atTop) (hp : ∀ᶠ j in m, 0 < a j) :
    ∃ s > (0 : ℝ), ∃ M > (0 : ℝ), ∃ K : Family N a,
      Point P χ l m N a (rescale s d.x) K M := by
  obtain ⟨c,hc,he⟩ := chosen (d.x.component d.charge) hs d.positive d.charge d.nonzero
  let M := max c⁻¹ ‖(rescale c⁻¹ d.x).state 0‖
  have hm : c⁻¹ ≤ M := le_max_left ..
  have hi := inv_pos.mpr hc
  have aux (j : κ) : ∃ Q : ∀ i, Kernel ↥(square (size (a j) (N i))),
      0 < a j → (∃ b : Board l N (a j), b.VacuumLimit d.x) →
        Board.Records l N (a j) (rescale c⁻¹ d.x) Q M := by
    by_cases h : 0 < a j ∧ ∃ b : Board l N (a j), b.VacuumLimit d.x
    · obtain ⟨ha,b,hb⟩ := h
      obtain ⟨Q,hq⟩ := b.realize hn ha hb
      exact ⟨fun i => (Q i).scaled hi.le,fun _ _ => hq.scaled hi.le hm⟩
    · exact ⟨fun _ => ⟨fun _ => 0,continuous_const,fun _ => le_rfl⟩,
        fun h' h'' => (h ⟨h',h''⟩).elim⟩
  choose Q hQ using aux
  refine ⟨c⁻¹,hi,M,hi.trans_le hm,Q,?_,?_,le_max_right ..,?_⟩
  · change P.project χ (c⁻¹ • d.x.state 0) = c⁻¹ • d.x.state 0
    rw [map_smul,d.charge]
  · change d.x.mode (P.bottom χ) = _ at he
    change c⁻¹ • d.x.mode (P.bottom χ) = _
    rw [he,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  · filter_upwards [hp,d.realization] with j hj hh
    exact hQ j hj hh

theorem Disk.pair (d : Disk P χ l m N a) (e : Disk P ψ l m N a)
    (hs : SimpleBottom P χ) (hs' : SimpleBottom P ψ)
    (he : P.bottom ψ = P.bottom χ) (q : Fin 3) (ht : Current.BoundedTwist)
    (hd : 0 ≤ P.bottom χ) (hn : Tendsto N l atTop)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ j in m, 0 < a j) :
    ∃ s > (0:ℝ), ∃ t > (0:ℝ), ∃ M > (0:ℝ),
    ∃ (K J : Family N a) (Q : ℝ × κ × ι → Wall.Pair),
      Point P χ l m N a (rescale s d.x) K M ∧
      Point P ψ l m N a (rescale t e.x) J M ∧
      Represents l m a (P.bottom χ) (sample K) Q ∧
      Exterior.Represents l m (Exterior.translated q N a (P.bottom χ) (sample J))
        (P.bottom χ) Q ∧
      Exterior.Near (Exterior.limits l m) (fun z => N z.2.2) Q (P.bottom χ) ∧
      Exterior.Far (Exterior.limits l m) (fun z => N z.2.2) Q := by
  obtain ⟨s,hs,A,hA,K,hK⟩ := d.point hs hn hp
  obtain ⟨t,ht',B,_,J,hJ⟩ := e.point hs' hn hp
  have h₁ := hK.mono (le_max_left A B)
  have h₂ := hJ.mono (le_max_right A B)
  have h₃ := hA.trans_le (le_max_left A B)
  obtain ⟨Q,hQ⟩ := Positive.pair (h₁.preparation hd) (h₂.preparation (by rwa [he]))
    he q ht hd h₃.le hn ha hp
  exact ⟨s,hs,t,ht',max A B,h₃,K,J,Q,h₁,h₂,hQ⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
