module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Label

/-! Move a stationary report back to the sequence on which the zero equation holds eventually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Reports

open Filter Meet Network
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {l : Filter ℕ} {a a' : ℕ → ℝ} {B D : ℕ} {H b : ℝ}
    {a₁ a₂ b₁ b₂ Δ β : ℝ} {c : κ → Eliminate.Label a₁ a₂ →₀ ℝ}
    {d : κ → Eliminate.Label b₁ b₂ →₀ ℝ}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem places (U : Data F a B) (ha : a =ᶠ[l] a') (P : ℝ → Graph.Slot → Prop)
    (hp : ∀ᶠ v : Graph.Place (graph Δ c d β U) in comap Graph.Place.time (comap Label.time l),
      P (a v.time.time) v.value) :
    ∀ᶠ v : Graph.Place (graph Δ c d β (copy U a')) in comap Graph.Place.time (comap Label.time l),
      P (a' v.time.time) v.value := by
  apply (each _ _).mpr
  have he := labels U ha (fun s t V => Each P (a s) (assemble Δ c d β t V))
    ((each _ _).mp hp)
  filter_upwards [he,tendsto_comap.eventually ha] with q hq hq'
  rw [← hq']
  exact hq

theorem transfer (U : Data F a B) (ha : a =ᶠ[l] a')
    (ht : Graph.Transfer (comap (Graph.Place.time (S := graph Δ c d β U)) (comap Label.time l))
      (fun v => a v.time.time) Graph.Place.value H b D) :
    Graph.Transfer (comap (Graph.Place.time (S := graph Δ c d β (copy U a'))) (comap Label.time l))
      (fun v => a' v.time.time) Graph.Place.value H b D := by
  refine ⟨⟨fun m => ?_,fun R => ?_⟩,?_⟩
  · exact places U ha
      (fun t e => WordJet.radius WordJet.realNorm m (Real.sqrt t)⁻¹ e.series ≤ e.cost)
      (ht.control.bounded m)
  · filter_upwards [ht.control.accuracy R] with m hm
    exact places U ha (fun t e => |e.prediction - WordJet.read m e.series| ≤ t^R) hm
  exact places U ha (fun t e => |e.prediction| ≤ e.cost ∧
    |e.actual - e.prediction| ≤ Real.exp (H * (1-Real.log t) - b * ⌈(D:ℝ)*(1-Real.log t)⌉₊))
    ht.stationary

variable {X : Type}
    {y y' : ℕ → X} {Z Z' : ℕ → Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction}

theorem congr (h : Reports l y a F Δ β c d p Z) (hy : y =ᶠ[l] y') (ha : a =ᶠ[l] a')
    (hz : Z =ᶠ[l] Z') : Reports l y' a' F Δ β c d p Z' := by
  intro B
  obtain ⟨K,H,b,hK,hH,hb,hd⟩ := h B
  refine ⟨K,H,b,hK,hH,hb,?_⟩
  filter_upwards [hd] with D hD
  obtain ⟨U,hu,ht⟩ := hD
  refine ⟨copy U a',?_,transfer U ha ht⟩
  have he := labels U ha (fun s t V =>
    (program Δ c d t).finish PowerSeries.C (fun j => (V j).series) =
      p s (depth a D s) t (y s) ∧
    (assemble Δ c d β t V).target = Z s t ∧
    ∀ i, ∀ j ∈ (program Δ c d t).factors i, Graph.Charge (V j) K (Cut.length j)) hu
  filter_upwards [he,tendsto_comap.eventually hy,tendsto_comap.eventually ha,
    tendsto_comap.eventually hz] with q hq h₁ h₂ h₃
  have hd' : depth a D q.time = depth a' D q.time := by rw [depth,depth,window,window,h₂]
  rw [← hd',← h₁,← h₃]
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Reports
end
