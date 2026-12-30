module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The frozen rows on a child have a first moment bound uniform
in the public labels. With a sufficiently fine grid they are an
admissible fixed table on that child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory StatisticalMechanics Critical NonGaussian Filter
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Match.Stair (Region)
open Recovery.Letter.Piece (Index Row Heights Vector read continuous_read)
open Recovery.Letter.Quantize (Plan)
open Recovery.Letter.White (signal)
open Block (width)
open Sheet (First FixedTable)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {q r g n L : ℕ} {c i : Site} {ν μ : ProbabilityMeasure Ω} {m κ δ K d : ℝ}

def envelope (q n : ℕ) (m κ : ℝ) :=
  Real.sqrt (κ * (m*2)) * Fintype.card (Row q n × Fin 2)

theorem envelope_nonneg (q n : ℕ) (m κ : ℝ) : 0 ≤ envelope q n m κ := by
  unfold envelope
  positivity

theorem value_bound (hν : IsFreeBoundaryState betaChi ν) (hr : r = width g * n) (hm : 0 < m)
    (w : Site → Heights q) (hμ : Region μ c L i) (hk : ratio ν g L ≤ κ) :
    Integrable (fun σ => ‖value ν c L hr m w i σ‖) μ.toMeasure ∧
    (∫ σ, ‖value ν c L hr m w i σ‖ ∂μ.toMeasure) ≤ envelope q n m κ := by
  let X := read ν c L q n i
  let a := Real.sqrt (κ * (m*2))
  have hp : 0 ≤ a := Real.sqrt_nonneg _
  have hi := (continuous_value ν c L hr m w i).norm.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  have hj := (continuous_read ν c L q n i).norm.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  refine ⟨hi,(integral_mono hi (hj.const_mul a) fun σ => ?_).trans ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hp (norm_nonneg (X σ)))).mpr fun k => ?_
    rw [value,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (norm_le_pi_norm (X σ) k) (norm_nonneg _) hp
    have hu := (part hr w i k.1).property
    refine mul_le_mul hk (mul_le_mul_of_nonneg_left ?_ hm.le)
      (mul_nonneg hm.le (add_nonneg zero_le_one hu.1)) ((ratio_mem hν g L).1.le.trans hk)
    linarith only [hu.2]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Draw.read_moment hν hμ q n) hp

def fixedRows (hν : IsFreeBoundaryState betaChi ν) (c : Site) (L : ℕ)
    (hr : r = width g * n) (hm : 0 < m) (w : Site → Heights q) (hq : 0 < q) (hn : 0 < n)
    (hd : ((q*n:ℕ):ℝ)⁻¹ ≤ d) (hK : 2 ≤ K) : First Unit (Row q n) q d K m c L where
  cell := (Sheet.Second.tile c L hq hn le_rfl hd).cell
  label _ := Prod.fst
  weight i _ j := ratio ν g L * (m * (1 + (part hr w i j : ℝ)))
  inside _ _ := Finset.filter_subset _ _
  apart := (Sheet.Second.tile c L hq hn le_rfl hd).disjoint
  small := (Sheet.Second.tile c L hq hn le_rfl hd).small
  positive i _ j := mul_pos (ratio_mem hν g L).1
    (mul_pos hm (add_pos_of_pos_of_nonneg one_pos (part hr w i j).property.1))
  bound i _ j := by
    have hu := (part hr w i j).property
    refine (mul_le_of_le_one_left (mul_nonneg hm.le (add_nonneg zero_le_one hu.1))
      (ratio_mem hν g L).2).trans ?_
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu.2,hK]) hm.le
  measurable _ _ := measurable_const

theorem fixed_rows (hν : IsFreeBoundaryState betaChi ν) (c : Site) (L : ℕ)
    (hr : r = width g * n) (hm : 0 < m) (w : Site → Heights q) (hq : 0 < q) (hn : 0 < n)
    (hd : ((q*n:ℕ):ℝ)⁻¹ ≤ d) (hK : 2 ≤ K) :
    (fixedRows hν c L hr hm w hq hn hd hK).rows (boxSum ν (width L)) =
      fun i σ _ => value ν c L hr m w i σ := by
  funext i σ e k
  have hp : 0 < ratio ν g L * (m * (1 + (part hr w i k.1 : ℝ))) :=
    (fixedRows hν c L hr hm w hq hn hd hK).positive i e k.1
  simp only [First.rows,signal,Real.sqrt_div hp.le,fixedRows,Sheet.Second.tile,
    value,Recovery.Letter.Piece.read,Stress.Fixed.Construction.Signal.field,
    Recovery.Letter.Piece.coefficient,← Finset.mul_sum]
  ring

theorem fixed {H : Type} [MeasurableSpace H] (P : Plan H (volume : Measure (Heights q)))
    (hν : IsFreeBoundaryState betaChi ν) (c : Site) (L : ℕ)
    (hr : r = width g * n) (hm : 0 < m) (w : Site → H) (hq : 0 < q) (hn : 0 < n)
    (hd : ((q*n:ℕ):ℝ)⁻¹ ≤ d) (hK : 2 ≤ K)
    (h : Sufficient (Row q n) (envelope q n m 1) δ P.m) :
    FixedTable ν q d K m δ (chunk P ν c L hr m w) := by
  refine ⟨Unit,Row q n,inferInstance,inferInstance,Measure.dirac (),inferInstance,
    fixedRows hν c L hr hm (level P ∘ w) hq hn hd hK,?_⟩
  rw [fixed_rows]
  exact ⟨h.rebuild P.size (window ν c L hr m (level P ∘ w))
    (fun _ _ hμ => value_bound hν hr hm _ hμ (ratio_mem hν g L).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
