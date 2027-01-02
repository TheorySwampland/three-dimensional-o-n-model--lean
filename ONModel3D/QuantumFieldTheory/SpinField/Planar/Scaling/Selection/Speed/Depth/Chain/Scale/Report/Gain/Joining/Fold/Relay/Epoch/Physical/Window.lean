module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Sample

/-! Take the common late window before choosing a direction, stopping
radius or arm length. Use the observed child as the base of each table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late late_stage)
open Meet.Weight (actual)
open Meet.Mixing (mean)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {κ A X : Type} [Fintype κ] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m L s n₀ B : ℕ} {d A₀ C b₀ ξ τ θ η : ℝ} {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {hν : IsFreeBoundaryState betaChi ν} {b : Book κ} [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)} {R : Spacing}
    {ψ : RealTest} {g : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {l : Filter ℕ} {w J : ℕ → ℝ}

theorem window (hs : Sensors ν ψ g ξ τ hc β q l (actual w J) L s θ η)
    (hw : Meet.PositiveScale l w) (hc₀ : Depth.Common l w J) (hl : l ≤ atTop)
    (hm : 1 < width m)
    (hh : ∀ᶠ n in l, ∀ j ≤ actual w J n, ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ,
      (B:ℝ)^i*r.val ≤ (width m:ℝ)^j →
      let t := Layout.wall (depth m L s n j) B R r i
      n₀ ≤ t ∧ Height.Effective e ν A₀ C b₀ B t
        (Short.inner hν R b.unit b.base b.left t) (Short.outer hν R b.unit b.base b.right t))
    (hbase : ∀ i t, Baseline U i t)
    (hq : ∀ i t S, Profile.base ∘ Profile.test U i t (S := S) = mean (q i t) S)
    (L₀ : ℕ) :
    ∀ᶠ z : ℕ × ℕ in late l (actual w J),
      let D := depth m L s z.1 z.2
      ∃ V : Sensor (A × Tag.Bits) 0 D, ∃ W : Sensor (A × Tag.Bits) 0 (combine m D),
        Sample hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ hc β q θ η hbase z V W := by
  have hj : ∀ᶠ z : ℕ × ℕ in late l (actual w J), z.2 ≤ actual w J z.1 := by
    rw [late,eventually_inf_principal]
    exact .of_forall fun _ h => h
  filter_upwards [hs L₀,hj,late_stage.eventually hh,
    late_stage.eventually (reserve hw hc₀ hl hm R L s L₀)] with z hz ht he hr
  obtain ⟨hL,V,W,ha,hV,hW,h₁,h₂⟩ := hz
  refine ⟨V,W,hL,(hr _ ht).2,he _ ht,ha,hV,hW,h₁,h₂,?_,hV.repeated⟩
  intro x
  exact Expense.table_measured (U := U) (S := Layout.domain m z.2) (Y := V)
    (hbase z.1 (-(z.2:ℤ))) x (hq z.1 _ _) hV.draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical
end
