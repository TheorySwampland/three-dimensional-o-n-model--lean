module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData
import Mathlib.Analysis.SpecificLimits.Basic

/-! Apply the renewal argument to the actual magnetic equation. The
width of the response package may differ from that of the measured rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- One coefficient of the compensated renewal. -/
def level_operator (ι : Type*) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (n : ℕ) : Table.Map (ℕ × (ι × ι)) →L[ℝ] (ι → ℝ) →L[ℝ] ι → ℝ :=
  (Flow.matrix (κ := ι) (ι := ι)).comp (Flow.Frame.level n)

theorem level_operator_norm (n : ℕ) :
    ‖level_operator ι n‖ ≤ Flow.Frame.updateBound (κ := ι) n := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Flow.Frame.updateBound,mul_comm]
  exact mul_le_mul_of_nonneg_right (Flow.Frame.level_norm n) (norm_nonneg _)

omit [DiscreteMeasurableSpace ι] in
theorem update_summable : Summable (Flow.Frame.updateBound (κ := ι)) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _


variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {β v : Flow.Wide} {z : Table.Map F.Tone}
    {e : Chart.Equation z (Fin r → ℝ) (Flow.Frame.Solvable.Variables ι r)
      (Flow.Frame.Solvable.Variables ι r)}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {p : Family ℕ X (Table.Map F.Tone)}
    {u : Family ℕ X X} {U : Family ℕ X (X →L[ℝ] ι → ℝ)}
    {a : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))}

theorem frame_sample
    (data : s.PeriodData) (hβ : β.val ≤ v.val) (hz : z = F.slice o β.width)
    (hmap : e.map = (s.equationAt v).map) (hbase : e.base = (s.equationAt v).base)
    (hlast : e.last = (s.equationAt v).last)
    (hrhs : ∀ x, e.rhs x = (s.equationAt v).rhs (F.widen β.val v.val x))
    (D : X ≃L[ℝ] (Fin r → ℝ)) (hw : PositiveScale l w) (hd : d =O[l] w)
    (hu : BoundedCoeff l u) (h₀ : ∀ n, origin (u n) = d n)
    (h₁ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0))
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 z))
    (ha : Evaluates l w p (s.rates β) a)
    (hQ : Evaluates l w (derivative u) (period_power F.long) Q)
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1)))
    (hU₀ : Tendsto (fun n => origin (U n)) l (𝓝 (data.column.comp D.toContinuousLinearMap)))
    (hr : Modulo l w u U (gather_update level_operator_norm update_summable a U Q)) :
    let R := outer_response data.project U
    Nondegenerate l R ∧ BoundedCoeff l R ∧ BoundedCoeff l (fun n => R (n+1)) ∧
      Translates l w d R (fun n => R (n+1)) ∧ Nonempty (e.Sample l w p u R) := by
  obtain ⟨hb,hs,_,hl⟩ := data.formulas β
  have hdata : ∀ᶠ x in 𝓝 z, e.rhs x = (Flow.Frame.functional r (s.rates β x),0,1) := by
    rw [congrArg nhds hz]
    filter_upwards [s.rates_widen β v hβ] with x hx
    rw [hrhs,(data.formulas v).2.2.1,hx]
  have hv : ContinuousAt (s.rates β) z := hz.symm ▸ (s.rates_analytic β).continuousAt
  have he : e.base = (Flow.Frame.functional r (s.rates β z),data.column,0) := by
    refine hbase.trans ?_
    rw [hz]
    exact hb
  exact sample_renewal (e := e) (k := F.long) (rates := s.rates β)
    level_operator_norm update_summable he (fun y => (congrFun hmap y).trans (hs y))
    hdata (fun y => (congrArg (fun L => L y) hlast).trans (hl y)) data.normalized
    D hw hd hu h₀ h₁ hp ho hv ha hQ hU hU' ht hU₀ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
