module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Specialize

/-! Sample the implicit fixed point. Its n-th term uses the same
displayed transfer matrix as the local renewal at energy three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Letter.Period Letter.Period.Magnetic.Germ
open Slot (Room Placement discount atLevel ladders)
open Filter Module
open scoped Topology Classical

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {u : Wide} (d : s.PeriodData)
    {P : (κ → ℝ) →L[ℝ] τ → ℝ} {S : (τ → ℝ) →L[ℝ] κ → ℝ}
    {x : (ι → ℝ) → Table.Map F.Tone}
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem concrete_entry {K I : Type} [Fintype K] [Fintype I] [d : DecidableEq K]
    (i : I) (j : K) (L : (K → ℝ) →L[ℝ] I → ℝ) : entry i j L = L (Pi.single j 1) i := by
  have hs := Subsingleton.elim d (fun a b : K => Classical.propDecidable (a = b))
  cases hs.symm
  rfl

def chainStep (o : F.Tables) (u : Wide) (n : ℕ) (y : Table.Map F.Tone) :=
  discount F (F.ratio.val^3) n • atLevel (n+1) (ladders o u y)

theorem step_analytic (o : F.Tables) (u : Wide) (n : ℕ) :
    AnalyticAt ℝ (chainStep o u n) (F.slice o u.width) :=
  (analyticAt_const (v := discount F (F.ratio.val^3) n)).smul (((atLevel (κ := κ) (n+1)).analyticAt _).comp (Slot.ladders_analytic o u))

set_option maxHeartbeats 1000000 in
include d in
theorem recurrence (hp : s.fold = Frame.array P) (hs : s.spread = Frame.array S)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o u.width)
    (i : τ) (j : Fin r) (μ : Dual ℝ (Separated.Quotient Z M)) :
    HasSum (fun n : ℕ => μ (sample Z M (fun z =>
      P (chainStep o u n (x z) (lift s u S (x z)
        ((power s u (x z) ^ (n+1)) (Pi.single j 1)))) i)))
      (μ (sample Z M (fun z => solution s u (x z) (Pi.single j 1) i))) := by
  have ht := hx.continuousAt.tendsto
  rw [hx₀] at ht
  have hA := (power_analytic u d).comp_of_eq hx hx₀
  have h₀ : |(1/2:ℝ)| * ‖(power s u ∘ x) 0‖ < 1 := by
    rw [Function.comp_apply,hx₀]
    exact power_small u d
  have hY := (solution_analytic s u).comp_of_eq hx hx₀
  have hsp := (ContinuousLinearMap.analyticAt (𝕜 := ℝ)
    (E := Column (Fin r → ℝ) (τ → ℝ))
    (F := Seq ((Fin r → ℝ) →L[ℝ] Fin r → ℝ) →L[ℝ]
      Seq (Column (Fin r → ℝ) (τ → ℝ))) Flow.spread _).comp hY
  have H := sample_update r Z M ((s.rates_analytic u).comp_of_eq hx hx₀)
    (analytic_apply hsp ((powers_analytic h₀).comp hA)) i j μ
  have hv : sample Z M (fun z => solution s u (x z) (Pi.single j 1) i) =
      sample Z M (fun z => entry i j (Frame.functional r (s.rates u (x z))
        (Flow.spread (solution s u (x z)) (powers (1/2) (power s u (x z)))))) := by
    apply Slot.Grid.congr
    filter_upwards [ht.eventually (satisfies u d)] with z hz
    rw [concrete_entry]
    exact congrArg (fun T : Column (Fin r → ℝ) (τ → ℝ) => T (Pi.single j 1) i) hz.1
  rw [hv]
  refine H.congr_fun fun n => congrArg μ (Slot.Grid.congr Z M ?_)
  have hn := (hA.continuousAt.norm.const_mul _).eventually_lt_const h₀
  filter_upwards [hn,ht.eventually (step_near s u hp hs)] with z hz he
  change |(1/2:ℝ)| * ‖power s u (x z)‖ < 1 at hz
  change _ = entry i j ((matrix (Frame.level n (s.rates u (x z)))).comp
    (Flow.spread (solution s u (x z)) (powers (1/2) (power s u (x z))) n))
  rw [Flow.spread_apply,powers_apply hz,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.smul_comp,he n,concrete_entry]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
