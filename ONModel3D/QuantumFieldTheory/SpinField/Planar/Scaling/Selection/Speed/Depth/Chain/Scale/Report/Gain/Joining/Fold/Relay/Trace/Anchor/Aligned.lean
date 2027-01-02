module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Anchor.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Select

/-! Keep the exact constant coefficient at every used sensor outcome. The global trim only repairs unused values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Anchor

open Relay.Restore Relay.Restore.Terminal
set_option maxHeartbeats 1800000

open Critical MeasureTheory NonGaussian Reference Filter Finset
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open TreeJet (Kernel Model)
open TreeJet.Entry (sample)
open TreeJet.Layout (sensor)
open Layout (Readout level wall mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {A κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    {ε D β η C δ H c : ℝ} {m N j B n i L l : ℕ} {p x : Site} {R ρ r : Spacing}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : Fin 2 → A → ℝ} {u₁ : Letters A}
    {g g₁ : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "d" => Layout.smallWall L ρ (Flow.Mark.Book.unit b) v

def Aligned (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (Q : Model (↥U → A)) (f : Fin 2 → A → ℝ) (u₁ : Letters A)
    (g₁ : Readout A ℝ m N j ρ) :=
  ∀ {x : Point 2} (hx : radius x ≤ 4), x ∈ positions b → ∀ k : Fin 2,
    let hz := h.plan.zone i hi
    let h₀ := hz.foot hx
    let W := h₀.sample h.interior
    let a := mark p b.unit v x k
    let V := Expense.pointKernel A ⟨a.1,point_mem h₀⟩

    g₁ a = Q.average W V (normalized f u₁ a.2.1 k)

theorem choose (hr : Reads h hi P Q f u₁ g C η) (hC : 0 ≤ C) :
    ∃ g₁, Aligned h hi Q f u₁ g₁ ∧ Close h hi P Q g₁ g C η := by
  let g₁ := trim C (child K Q f u₁ N ρ)
  have he : Aligned h hi Q f u₁ g₁ := by
    intro x hx hm k
    have hz := h.plan.zone i hi
    let a := mark p b.unit v x k
    have e : TreeJet.Entry.support K (sensor m N ρ j a) ⊆ U :=
      ((hz.foot hx).sensor h.interior).within
    exact child_eq (f := f) (u₁ := u₁) e (point_mem (hz.foot hx)) (hr hx hm k).upper
  refine ⟨g₁,he,trim_cap hC _,?_⟩
  intro x hx hm k
  dsimp only
  rw [he hx hm k]
  exact hr hx hm k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Anchor
end
