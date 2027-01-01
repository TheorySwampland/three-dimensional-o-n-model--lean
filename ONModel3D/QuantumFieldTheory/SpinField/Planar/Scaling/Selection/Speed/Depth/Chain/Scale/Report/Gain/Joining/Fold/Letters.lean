module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Return
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Width

@[expose] public section
noncomputable section

/-! The rates, the weighted arms and the column at zero lag are
measured before adding the signed correction to the raw table. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {σ : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    [Nonempty κ]
    {c : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}
    {t : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}

    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {axis : X ≃L[ℝ] (Fin r → ℝ)}

open Fold

set_option maxHeartbeats 1200000 in
omit [Nonempty κ] in
theorem return_column (hw : PositiveScale l w) (hd : d =O[l] w)
    (hv : BoundedCoeff l v) (hbase : ∀ n, origin (v n) = d n)
    (h₀ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0))
    {P : Family ℕ X (Flow.Seq (X →L[ℝ] X))}
    {rates : Family ℕ X (Table.Map (ℕ × (ι × ι)))}
    (hP : Evaluates l w (derivative v) (period_power F.long) P)
    (hr : BoundedCoeff l rates)
    (hs : BoundedCoeff l S) (hn : BoundedCoeff l (fun n => S (n+1)))
    (ht : Translates l w d S (fun n => S (n+1)))
    (hL : Tendsto (fun n => origin (current S n)) l
      (𝓝 (data.column.comp axis.toContinuousLinearMap)))
    (hturn : Close l w S (Series.apply (Fold.step (derivative v))
      (Move.transfer (Move.read (advance F.long) (fun n => S (n+1))) v)))
    (hA : FiniteArms l w (level_operator ι) rates (track F.long S 0) (current S)) :
    Modulo l w v (current S)
      (gather_update level_operator_norm update_summable rates (current S) P) := by
  have he : (fun n => origin (v n)) = d := funext hbase
  rw [← he] at hd ht
  have hb : BoundedCoeff l (track F.long S 0) :=
    bounded_linear (stride F.long (F.long-0)) hs
  have hf := FiniteArms.close (X := X) (K := ι → ℝ) (m := level_operator ι)
    (c := ‖(Flow.matrix : Table.Map (ι × ι) →L[ℝ] (ι → ℝ) →L[ℝ] ι → ℝ)‖)
    level_operator_norm update_summable hr hb hA
  exact Fold.column_update (X := X) (K := ι → ℝ) (k := F.long) (m := level_operator ι)
    (c := Flow.Frame.updateBound (κ := ι)) (A := derivative v) (V := S)
    level_operator_norm update_summable F.long_pos hw hv hd
    (bounded_deriv hv) h₀ hs hn ht hL hP hturn hr hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

/-! Apply the period equation of the actual frame before taking
any detector derivative. The field between the two widths uses
the same measured projection as the column update. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {β v : Flow.Wide} {z : Table.Map F.Tone}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {p : Family ℕ X (Table.Map F.Tone)}
    {u : Family ℕ X X} {U : Family ℕ X (X →L[ℝ] ι → ℝ)}
    {a : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))}


open Fold

variable [Nonempty κ]
variable {α : Flow.Wide} {q : Family ℕ X (Table.Map F.Tone)}
    {θ : ℝ} {Ω : Type*} {test : Ω → Table.Map F.Tone →L[ℝ] ℝ}
    {W : Table.Map F.Tone → Corrections (Fin r → ℝ) →L[ℝ]
      (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {A : Table.Map F.Tone → (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {K : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem correction_of_rates (data : s.PeriodData) (hβ : β.val < v.val)
    (D : X ≃L[ℝ] (Fin r → ℝ)) (hw : PositiveScale l w) (hd : d =O[l] w)
    (hu : BoundedCoeff l u) (h₀ : ∀ n, origin (u n) = d n)
    (h₁ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0))
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 (F.slice o β.width)))
    (ha : Evaluates l w p (s.rates β) a)
    (hQ : Evaluates l w (derivative u) (period_power F.long) Q)
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1)))
    (hU₀ : Tendsto (fun n => origin (U n)) l (𝓝 (data.column.comp D.toContinuousLinearMap)))
    (hr : Modulo l w u U (gather_update level_operator_norm update_summable a U Q))
    (hq : Stronger l w d (F.widen α.val β.val) (F.slice o α.width) (F.slice o β.width) p q)
    (hrows : PeriodRows θ (F.slice o α.width) (F.widen β.val v.val) test
      ((s.equationAt β).period ∘ F.widen α.val β.val)
      (s.flow β.val v.val ∘ F.widen α.val β.val) A W)
    (hk : Evaluates l w q A K)
    (hi : Modulo l w u (derivative (Move.read (F.widen β.val v.val) p))
      (K ⋄ outer_response data.project U)) :
    ∃ (c : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone))
      (t : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)),
      HasFPowerSeriesAt (s.flow β.val v.val) t (F.slice o β.width) ∧
      BoundedCoeff l c ∧ Move.Adjacent l w d c ∧
      (∀ᶠ n in l, ∀ j, j = n ∨ j = n+1 →
        origin (c j) = corrector θ ((s.equationAt β).period ∘ F.widen α.val β.val) W (origin (q j))) ∧
      let R := outer_response data.project U
      let L := F.widen β.val v.val
      Modulo l w u (derivative (Move.read L p) + (fixed X L ⋄ (c ⋄ R)) ⋄ derivative u)
        (atTable t (F.slice o β.width) p ⋄ R) := by
  obtain ⟨m,hm⟩ := (s.equationAt β).period_analytic
  obtain ⟨hR,hM⟩ := measure_period data hm D hw hd hu h₀ h₁ hp ho ha hQ hU hU' ht hU₀ hr
  obtain ⟨t,ht⟩ := Flow.Joint.Arc.flow_analytic s (η := β) (β := v) hβ
  obtain ⟨c,hc,hc',he,h⟩ :=
    hrows.drive ht hm (data.period_zero β) hp ho hw hd hq hu hR hM hk hi
  exact ⟨c,t,ht,hc,hc',he,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

/-! Use the uncorrected contact rows to measure the period and
then the insertion. The correction of the table at a visit and its
successor uses the same analytic operator. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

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
    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {axis : X ≃L[ℝ] (Fin r → ℝ)}

open Fold

variable {α : Flow.Wide} {q : Family ℕ X (Table.Map F.Tone)}
    {θ : ℝ} {Ω : Type*} {test : Ω → Table.Map F.Tone →L[ℝ] ℝ}
    {W : Table.Map F.Tone → Corrections (Fin r → ℝ) →L[ℝ]
      (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {A : Table.Map F.Tone → (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {K : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6144 in
theorem renewal_of_rows (hγ : u.val < γ.val)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (h₀ : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n) (hraw : ∀ n, origin (p n) = z₀ n)
    (hc : Residue.Observations l D f w h Z read σ p v ∧
      Adjacent l w d p ∧ Adjacent l w d v)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (hs : BoundedCoeff l S) (hn : BoundedCoeff l (fun n => S (n+1)))
    (ht : Translates l w d S (fun n => S (n+1)))
    (hL : Tendsto (fun n => origin (current S n)) l
      (𝓝 (data.column.comp axis.toContinuousLinearMap)))
    (hturn : Close l w S (Series.apply (Fold.step (derivative v))
      (Move.transfer (Move.read (advance F.long) (fun n => S (n+1))) v)))
    (hA : FiniteArms l w (level_operator ι) (atTable a (F.slice o u.width) p)
      (track F.long S 0) (current S))
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) p q)
    (hrows : PeriodRows θ (F.slice o α.width) (F.widen u.val γ.val) test
      ((B.equationAt u).period ∘ F.widen α.val u.val)
      (B.flow u.val γ.val ∘ F.widen α.val u.val) A W)
    (hk : Evaluates l w q A K)
    (hi : Modulo l w v (derivative (Move.read (F.widen u.val γ.val) p))
      (K ⋄ outer_response data.project (current S))) :
    let C := corrector θ ((B.equationAt u).period ∘ F.widen α.val u.val) W
    let ρ := fun j => data.project.comp (origin (current S j))
    let z := fun j => z₀ j + C (origin (q j)) (ρ j (d j))
    Nonempty (Chain.Scale.Cap.Physical.Renewal data u γ.val D f h read σ Z l w z₀ z ρ d) := by
  intro C ρ z
  obtain ⟨Q,hQ⟩ := period_power_analytic (G := X) F.long
  obtain ⟨hr,hP⟩ := rates_and_powers hw h₀ hz hf hZ hv hc.1 ha hQ
  have h₁ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0) := by
    apply Series.operator_limit
    intro x
    simp only [derivative,origin_deriv,_root_.zero_apply]
    exact hc.1.drift.flat hz hf x 1 le_rfl
  have hupdate := return_column hw hd hv hbase h₁ hP hr.bounded hs hn ht hL hturn hA
  have ho := (hc.1.finite.first hz hf hZ 0).1
  rw [h₀] at ho
  obtain ⟨c,t,hflow,hb,hadj,he,hins⟩ := correction_of_rates data hγ axis hw hd hv hbase h₁
    hc.1.bounded ho hr hP (bounded_linear (Flow.Seq.eval 0) hs) (bounded_linear (Flow.Seq.eval 0) hn)
    (translate_read (Flow.Seq.eval 0) ht) hL hupdate hq hrows hk hi
  refine renewal_from_contact (t := t) hw h₀ hz hf hZ hv hbase hraw hc ha hQ axis
    (bounded_linear (Flow.Seq.eval 0) hs) (bounded_linear (Flow.Seq.eval 0) hn)
    (translate_read (Flow.Seq.eval 0) ht) hL hupdate hb hadj ?_ ?_ ?_
  · filter_upwards [he] with n hn' j hj
    rw [hn' j hj]
    exact ⟨rfl,rfl⟩
  · rw [h₀]
    exact hflow
  · rw [h₀]
    exact hins

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

end
