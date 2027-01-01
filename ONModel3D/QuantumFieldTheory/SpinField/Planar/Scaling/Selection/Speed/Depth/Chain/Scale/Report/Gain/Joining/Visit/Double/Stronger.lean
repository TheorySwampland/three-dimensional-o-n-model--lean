module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Observed

/-! The inner and outer measurements share the unweighted graph. At late visits the outer graph is exactly its widening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling

open Filter Asymptotics Module Meet Network
open Selection.Path (origin)
open Selection.Path.Series (Family)
open Selection.Path.Move (Adjacent)
open Meet.Weight (threshold actual Room)
open scoped Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {l : Filter ℕ} {w J : ℕ → ℝ} {α β γ : Flow.Wide}
    {H Λ : Type*} [NormedAddCommGroup H] {m : ℕ}
    {b : Basis (Fin m) ℝ X} {f : Fin m → MvPowerSeries (Fin m) ℂ}
    {h : X → H} {Z W : X → Table.Map F.Tone} {read : Λ → X} {step : Λ → Λ}
    {x : ℕ → X} {v : Family ℕ X X}
    {r : ℕ → F.Tone → ℝ} {z z' : ℕ → Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction} {C : ℝ}

variable {d : ℝ}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem Observed.stronger
    (a : Observed l w J F α r z p C b f h Z read step x v)
    (u : Observed l w J F β r z' p d b f h W read step x v)
    (ho : Flow.Steady F.cost F.period_pos o V) (hle : α.val ≤ β.val)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (h₀ : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i k, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv k (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (he : Z 0 = F.slice o α.width) :
    Fold.Stronger l w x (F.widen α.val β.val) (F.slice o α.width) (F.slice o β.width)
      u.raw a.raw :=
  Fold.Stronger.of_matches ho hle a.matched u.matched (graph_room hw hJ)
    a.records u.records h₀ hf hZ he a.view a.adjacent

theorem Observed.diagonal
    (a : Observed l w J F α r z p C b f h Z read step x v)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    {G : Arm.Rate} {E : ℝ}
    (hs : Arm.Stage l F (Meet.Weight.threshold w J) (Meet.Weight.actual w J) p r G C E)
    (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ s in l, ∀ y : X, ∀ t, F.size t ≤ Meet.Weight.threshold w J s →
      a.raw s k (fun _ => y) t =
        (Layer.load F α.val t)⁻¹ * PowerSeries.coeff k (p s (Meet.Weight.actual w J s) t y) := by
  have hr := graph_room hw hJ
  filter_upwards [a.matched.current hr z k hk,hs.graded,hr.depths C hs.initial]
    with s he hg hd y t ht
  have hj := Finset.mem_Icc.mpr
    ⟨(Weight.start_mono hs.initial ht).trans hd,le_rfl⟩
  rw [Observed.raw,he,ite_eq_left ht,Arm.layers,(hg _ ht _ hj).diagonal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling
end
