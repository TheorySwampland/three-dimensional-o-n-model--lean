module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Width

/-! Split the available cut width and transport an analytic representative and its force identities to either cut. -/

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

open Chain.Scale.Cap.Physical (CutWidths)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open Letter.Period.Magnetic.Print (scaled)

theorem between {a : ℕ} {σ : ℝ} (u : CutWidths a σ) :
    ∃ v : Flow.Wide, u.inner.val < v.val ∧ v.val < u.outer.val := by
  obtain ⟨t,ht,ht'⟩ := exists_between u.strict
  exact ⟨⟨t,u.inner.nonneg.trans ht.le,ht'.le.trans u.outer.le_one⟩,ht,ht'⟩

variable {T : Flow.Family → MvPowerSeries (Fin m) ℝ}
    {U : (Fin m → ℝ) → Table.Map F.Tone}

omit [FiniteDimensional ℝ X] in
theorem widen (ho : Flow.Steady F.cost F.period_pos o V)
    (hab : α.val ≤ β.val) (ha : AnalyticAt ℝ U 0) (hu : U 0 = F.slice o α.width)
    (b : Basis (Fin m) ℝ X) :
    let Z := F.widen α.val β.val ∘ U ∘ b.equivFunL
    AnalyticAt ℝ Z 0 ∧ Z 0 = F.slice o β.width := by
  refine ⟨((F.widen α.val β.val).analyticAt _).comp
    (ha.comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)),?_⟩
  simp only [Function.comp_apply,map_zero,hu,F.slice_widen ho α β hab]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem widen_force (hab : α.val ≤ β.val) (ha : AnalyticAt ℝ U 0)
    (hi : ∀ i, complexSeries _ (scaled F T α.val i) - scalar (fun y => U y i) ∈ forceIdeal f) :
    AnalyticAt ℝ (F.widen α.val β.val ∘ U) 0 ∧
      ∀ i, complexSeries _ (scaled F T β.val i) -
        scalar (fun y => (F.widen α.val β.val ∘ U) y i) ∈ forceIdeal f :=
  ⟨((F.widen α.val β.val).analyticAt _).comp ha,Fold.widen_ideal hab ha hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling
end
