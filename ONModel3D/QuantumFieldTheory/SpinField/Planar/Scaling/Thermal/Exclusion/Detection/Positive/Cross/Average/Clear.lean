module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Maximum

/-! The original magnetic wall decision also separates the averaged
pair. Only the target ground state is required to be invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Wall (Pair Observable vacuum)
open Mixing (turn averaged)
open Selection.Threshold (Fiber)
open Axial (far)
open Wall.Separation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {t ε : ℝ}
  (h : Realizes ν S p u Q) (hS : IsRawField S)

def miss (F : Decision (Annulus t)) (n : ℕ) : Observable :=
  ⟨fun σ => 1 - F.lattice h n σ,continuous_const.sub (F.continuous_lattice h hS n)⟩

theorem maximum_error (F : Decision (Annulus t)) (U : Pair) (n : ℕ)
    (he : |(∫ σ, miss h hS (maximum F) n σ ∂(fieldMeasure (averaged U)).toMeasure) -
      ∫ σ, miss h hS (maximum F) n σ ∂(fieldMeasure U).toMeasure| < ε) :
    (maximum F).scoreError h (averaged U) n < 4 * F.scoreError h U n + ε := by
  have hi (G : Decision (Annulus t)) :
      Integrable (miss h hS G n) (fieldMeasure U).toMeasure :=
    (miss h hS G n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm := integral_mono (hi (maximum F)) (hi F) fun σ =>
    sub_le_sub_left (maximum_le h hS F n σ) (1:ℝ)
  have hn : 0 ≤ ∫ σ, miss h hS F n σ ∂(fieldMeasure U).toMeasure :=
    integral_nonneg fun σ => sub_nonneg.mpr (F.lattice_bound h n σ).2
  have ht := maximum_cost h hS F n
  simp only [miss,ContinuousMap.coe_mk] at he hm hn
  unfold Decision.scoreError
  linarith only [ht,hm,hn,(abs_lt.mp he).2]

variable {ι : Type*} {l : Filter ι} {j : ι → ℕ} {m : ℕ} {P : Fiber}
  {C : ℕ → Frame P l} {χ : P.Charge} {K : Positive.Family (u ∘ j) Axial.width}
  {Y : ℕ × ι → Pair} {w : Filter (ℕ × ι)}

include hS

theorem clear (hj : Tendsto j l atTop) (ht : 0 < t) (hy : 2*(2*t+1) < far m)
    (hw : w ≤ atTop.curry l) (hg : Grounded C χ K) (hi : Fixed (C m) χ)
    (hr : Readout l (u ∘ j) (P.bottom χ) K m Y)
    (hc : Clear h w (fun z => j z.2) Y t) :
    Clear h w (fun z => j z.2) (fun z => averaged (Y z)) t := by
  intro ε hε
  have hn := h.strict.tendsto_atTop.comp hj
  obtain ⟨F,hF⟩ := hc (ε/8) (by positivity)
  have hu := uniform hn hg hi hr (by positivity : 0 < 2*t+1) hy (half_pos hε)
  refine ⟨maximum F,?_⟩
  filter_upwards [hF,hu.filter_mono hw] with z hz hz'
  have hd := hz' (miss h hS (maximum F) (j z.2)) ((maximum F).support h hS (j z.2))
    (fun σ => congrArg ((1:ℝ) - ·) (maximum_turn h hS F _ σ))
  exact (maximum_error h hS F (Y z) (j z.2) hd).trans (by linarith only [hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
