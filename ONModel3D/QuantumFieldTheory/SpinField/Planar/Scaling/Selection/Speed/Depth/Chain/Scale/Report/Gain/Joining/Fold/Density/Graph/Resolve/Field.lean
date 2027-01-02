module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Closing.Moving

/-! Contract the exact inverse solutions on an analytic neighborhood. Each physical coordinate reads the same signed sum as the supplied period layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {X G E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}

variable {H V U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V} (L : V →L[ℝ] U)
local notation "Col" => Flow.Column X G
local notation "Lines" => Both (Flow.Column X G)
local notation "Out" => X →L[ℝ] U

open Chart.Phase (geometric)

variable [CompleteSpace V] [CompleteSpace U]

theorem field (hY : PaidLayers θ Y) (ht : 0 < θ)
    {M : G →L[ℝ] G} {A : G →L[ℝ] U} {z : H}
    (hu : IsUnit (1+M)) (hf : IsUnit (upper X θ (1+M))) (hb : IsUnit (lower X θ (1+M)))
    (hc : ∀ j, recover θ j (charges θ (1+M)) = geometric (1+M) j)
    {Ω : Type} (test : Ω → U →L[ℝ] ℝ)
    (hs : ∀ u u' : U, (∀ i, test i u = test i u') → u = u')
    (ha : ∀ i, HasSum (fun j => (test i).comp (L.comp (Y j z))) ((test i).comp A)) :
    (contract L θ Y z).comp ((forward X θ (1+M)).prod (backward X θ (1+M))) =
      ContinuousLinearMap.compL ℝ X G U (total_field θ L Y z M A) := by
  refine ContinuousLinearMap.ext fun r => ContinuousLinearMap.ext fun x => hs _ _ fun i => ?_
  have h₁ := contract_at L hY ht z _ _ (branch_analytic hu hf hb r)
  have h₂ := hY.period_sum ht z L (test i) hu hc (ha i)
  have h₃ := ((test i).comp (ContinuousLinearMap.apply ℝ U x)).hasSum h₁
  have h₄ := (ContinuousLinearMap.apply ℝ ℝ (r x)).hasSum h₂
  exact h₃.unique h₄

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {r : ℕ} {N : Flow.Tuning κ} {o : F.Tables} {a : Flow.Family → ℝ}
    {B : F.Solvable ι N r o a} {α β γ : Flow.Wide} {τ : ℝ}
    {Z : Table.Map F.Tone → Layers F.Tone r}
    (data : B.PeriodData) (hz : PeriodLayers B α β τ Z)
    (hg : β.val < γ.val) (ht : θ ∈ Set.Ioo τ 1)

local notation "Y₀" => phaseEntry F.Tone r τ
local notation "L₀" => F.widen β.val γ.val

include data hg ht in
theorem physical :
    ∀ᶠ z in 𝓝 (F.slice o α.width),
      (contract L₀ θ Y₀ (Z z)).comp
        ((forward X θ (1 + (B.equationAt β).period (F.widen α.val β.val z))).prod (backward X θ (1 + (B.equationAt β).period (F.widen α.val β.val z)))) =
          ContinuousLinearMap.compL ℝ X (Fin r → ℝ) (Table.Map F.Tone) (hz.moving θ γ z) := by
  have he := F.slice_widen B.steady α β hz.room.le
  let W := (B.equationAt β).period ∘ F.widen α.val β.val
  have ha : AnalyticAt ℝ W (F.slice o α.width) :=
    (B.equationAt β).period_analytic.comp_of_eq ((F.widen α.val β.val).analyticAt _) he
  have h₀ : W (F.slice o α.width) = 0 :=
    (congrArg (B.equationAt β).period he).trans (data.period_zero β)
  have hm : Tendsto W (𝓝 (F.slice o α.width)) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
  have hs : θ ∈ Set.Ioo (0:ℝ) 1 := ⟨hz.interval.1.trans ht.1,ht.2⟩
  have hu := hm.const_add (1 : (Fin r → ℝ) →L[ℝ] Fin r → ℝ)
  rw [add_zero] at hu
  filter_upwards [hz.wide_sum hg,hm.eventually (recover_near _ hs),
    hu.eventually (valid (X := X) hs)] with z h hz' hw
  exact field L₀ (weighted_slices _ _ hz.interval.1.le ht.1) hs.1
    hw.1 hw.2.1 hw.2.2 hz'.2 Table.eval (fun _ _ h => Table.ext h)
    (fun t => single_row (h t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
