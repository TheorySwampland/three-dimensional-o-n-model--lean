module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Column

/-! Only the starting depth needs a growth estimate. At later depths compare
adjacent real measurements on the fixed finite basis of inserted directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Module Network Selection.Path WordJet PowerSeries
open Meet.Weight (start actual)
open Real (exp)
open scoped Topology

variable {κ ι X I : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (b : Basis I ℝ X) (B : F.Solvable ι N r o V)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    {l : Filter ℕ} {w J : ℕ → ℝ}

theorem column_refined
    (h : ∀ n, ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ M ≥ (0:ℝ),
      (∀ ε > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ i : ℕ, Meet.Weight.start C i ≤ actual w J s →
        ∀ u a x, ‖x‖ ≤ 1 →
          |coeff n (outer B E i (Meet.Weight.start C i) s x (b u) a)| ≤ A * exp (ε * Meet.Weight.start C i)) ∧
      ∀ᶠ s in l, ∀ i j : ℕ, Meet.Weight.start C i ≤ j → j < actual w J s → ∀ u a x, ‖x‖ ≤ 1 →
        |coeff n (outer B E i j s x (b u) a) - coeff n (outer B E i (j+1) s x (b u) a)| ≤
          M * exp (-c * j)) :
    RefinedField l w J (column b B E) := by
  intro n
  obtain ⟨C,hC,c,hc,M,hM,hh,hd⟩ := h n
  have hp := cost_nonneg b ι n
  refine ⟨C,hC,c,hc,_,mul_nonneg hp hM,?_,?_⟩
  · intro ε hε
    obtain ⟨A,hA,ha⟩ := hh ε hε
    refine ⟨_,mul_nonneg hp hA,?_⟩
    filter_upwards [ha] with s hs i hi
    rw [mul_assoc]
    exact sample_bound b (mul_nonneg hA (Real.exp_pos _).le) (hs i hi)
  filter_upwards [hd] with s hs i j hj hj'
  rw [column,column,← sample_sub,mul_assoc]
  refine sample_bound b (mul_nonneg hM (Real.exp_pos _).le) fun u a x hx => ?_
  simp only [Pi.sub_apply,map_sub]
  exact hs i j hj hj' u a x hx

theorem column_actual (data : B.PeriodData) (axis : X ≃L[ℝ] (Fin r → ℝ))
    (hw : Meet.PositiveScale l w) (hJ : Depth.Common l w J)
    (hd : RefinedField l w J (column b B E))
    (h : ∀ j s k y, Arm.Graded fun x => E s j (marks F 0 j k) x y)
    (ht : ∀ y a, Tendsto (fun z : ℕ × ℕ => coeff 0 (outer B E 0 z.1 z.2 0 y a))
      (atTop.curry l) (𝓝 (data.column (axis y) a))) :
    Tendsto (fun s => origin (lagCut w J (rawColumn w J (column b B E)) 0 s)) l
      (𝓝 (data.column.comp axis.toContinuousLinearMap)) :=
  hd.actual_limit hw hJ (column_limit b B E data axis h ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
