module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Renewal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! Use the true arm expansion with both endpoints at the lower time. After summing in the drift ideal the same zero-lag column enters the graph derivative and the two visits of the renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : Flow.Wide}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {σ : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    [Nonempty κ]
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {axis : X ≃L[ℝ] (Fin r → ℝ)}

open Fold

variable {α : Flow.Wide} {q : Family ℕ X (Table.Map F.Tone)}
    {θ δ : ℝ}


variable {A : ℕ → Family ℕ X (Table.Map (ℕ × (ι × ι)))}

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 6144 in
theorem renewal (hδ : Time.Margin F δ) (hu : α.val + δ * Tree.scope F < u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) (hγ : u.val < γ.val)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (h₀ : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n) (hraw : ∀ n, origin (p n) = z₀ n)
    (hc : Residue.Observations l D f w h Z read σ p v ∧
      Adjacent l w d p ∧ Adjacent l w d v)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (hA : A 0 = atTable a (F.slice o u.width) p)
    (hcut : ∀ s, ∃ L, ∀ i ≥ L, U i s = 0)
    (hU : Mild l U) (hU' : Mild l (fun i s => U i (s+1)))
    (hr : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w F.long n N b (centeredError U d m n))
    (hs : ∀ n N b : ℕ, OnWindow l w F.long n N b (shiftError U v n))
    (hcut' : ∀ s, ∃ L, ∀ i ≥ L, A i s = 0)
    (hD : Light l A) (hD' : Light l (fun i s => A i (s+1)))
    (hr' : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w (2*F.long) n N b (centered A d m n))
    (hs' : ∀ n N b : ℕ, OnWindow l w (2*F.long) n N b (moved A v n))
    (he : Measured l w F.long (level_operator ι) A U)
    (hL : Tendsto (fun n => origin (U 0 n)) l
      (𝓝 (data.column.comp axis.toContinuousLinearMap)))
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) p q)
    (hi : ∀ t, HasFPowerSeriesAt (Time.moving B hδ hu θ γ) t (F.slice o α.width) →
      Modulo l w v (derivative (Move.read (F.widen u.val γ.val) p))
        (atTable t (F.slice o α.width) q ⋄ outer_response data.project (U 0))) :
    let C := corrector θ ((B.equationAt u).period ∘ F.widen α.val u.val)
      (Time.compensation B hδ hu θ)
    let ρ := fun j => data.project.comp (origin (U 0 j))
    let z := fun j => z₀ j + C (origin (q j)) (ρ j (d j))
    Nonempty (Chain.Scale.Cap.Physical.Renewal data u γ.val D f h read σ Z l w z₀ z ρ d) := by
  intro C ρ z
  obtain ⟨t,hT⟩ := Time.moving_analytic data hδ hu hγ ht
  obtain ⟨Q,hQ⟩ := period_power_analytic (G := X) F.long
  obtain ⟨ha₀,hP⟩ := rates_and_powers hw h₀ hz hf hZ hv hc.1 ha hQ
  have h₁ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0) := by
    apply Series.operator_limit
    intro x
    simp only [derivative,origin_deriv,_root_.zero_apply]
    exact hc.1.drift.flat hz hf x 1 le_rfl
  obtain ⟨hB,hB',hm,hupdate⟩ := solution hw F.long_pos hv hd hbase hcut hU hU' hr hs
    hcut' hD hD' hr' hs' he h₁ hL hP
  rw [hA] at hupdate
  have ho := (hc.1.finite.first hz hf hZ 0).1
  rw [h₀] at ho
  obtain ⟨c,t',hflow,hb,hadj,hcorr,hins⟩ := correction_of_rates data hγ axis hw hd hv hbase h₁
    hc.1.bounded ho ha₀ hP hB hB' hm hL hupdate hq (Time.moving_rows data hδ hu hγ ht)
    (Evaluates.field hT hq.bounded hq.limit hw.zero) (hi t hT)
  refine renewal_from_contact (t := t') hw h₀ hz hf hZ hv hbase hraw hc ha hQ axis
    hB hB' hm hL hupdate hb hadj ?_ ?_ ?_
  · filter_upwards [hcorr] with n hn j hj
    rw [hn j hj]
    exact ⟨rfl,rfl⟩
  · rw [h₀]
    exact hflow
  · rw [h₀]
    exact hins

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
