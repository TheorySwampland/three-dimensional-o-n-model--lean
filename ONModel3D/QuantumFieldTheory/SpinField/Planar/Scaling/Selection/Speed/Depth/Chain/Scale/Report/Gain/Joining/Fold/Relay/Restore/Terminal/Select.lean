module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Table

/-! Select two uniformly bounded real tables on all marks, preserving every leg used by the template on the original fine sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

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
    {f : Fin 2 → A → ℝ} {u₁ u₀ : Letters A}
    {g g₁ g₀ : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n} {hp : ‖p‖ ≤ width m}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "d" => Layout.smallWall L ρ (Flow.Mark.Book.unit b) v

def Exact (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (Q : Model (↥U → A)) (f : Fin 2 → A → ℝ) (u₁ u₀ : Letters A)
    (g₁ g₀ : Readout A ℝ m N j ρ) :=
  ∀ {x : Point 2} (hx : radius x ≤ 4), x ∈ positions b → ∀ k : Fin 2,
    let hz := h.plan.zone i hi
    let h₀ := hz.foot hx
    let W := h₀.sample h.interior
    let a := mark p b.unit v x k
    let y := point 0 (parent m v) x
    let V := Expense.pointKernel A ⟨a.1,point_mem h₀⟩
    let V' := sample K (0,{y}) (parent_mem h₀ h.interior (reserve hz) (parent_dist hp v x))
    g₁ a = Q.average W V (normalized f u₁ a.2.1 k) ∧
    g₀ a = Q.average W V' (onParent f u₀ (Layout.height b.unit (parent m v)) k y)

structure Close (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (P : Sensor A 0 L) (Q : Model (↥U → A)) (g₁ g : Readout A ℝ m N j ρ) (C η : ℝ) : Prop where
  cap : ∀ a o, |g₁ a o| ≤ C
  leg : ∀ {x : Point 2} (hx : radius x ≤ 4), x ∈ positions b → ∀ k : Fin 2,
    let a := mark p b.unit v x k
    Comparison P Q (((h.plan.zone i hi).foot hx).sample h.interior)
      (Layout.site L p R (wall L B R r i) x) (Layout.smallWall L ρ b.unit v) (g₁ a) (g a) C η

theorem ReadsBoth.close (hr : ReadsBoth h hi hp P Q f u₁ u₀ g C η)
    (he : Exact h hi hp Q f u₁ u₀ g₁ g₀) (h₁ : ∀ a o, |g₁ a o| ≤ C)
    (h₀ : ∀ a o, |g₀ a o| ≤ C) :
    Close h hi P Q g₁ g C η ∧ Close h hi P Q g₀ g C η := by
  refine ⟨⟨h₁,?_⟩,⟨h₀,?_⟩⟩
  · intro x hx hm k
    dsimp only
    rw [(he hx hm k).1]
    exact (hr hx hm k).1
  intro x hx hm k
  dsimp only
  rw [(he hx hm k).2]
  exact (hr hx hm k).2

theorem ReadsBoth.choose (hr : ReadsBoth h hi hp P Q f u₁ u₀ g C η) (hC : 0 ≤ C) :
    ∃ g₁ g₀, Exact h hi hp Q f u₁ u₀ g₁ g₀ ∧
      Close h hi P Q g₁ g C η ∧ Close h hi P Q g₀ g C η := by
  let n₀ := Layout.height b.unit (parent m v)
  let g₁ := trim C (child K Q f u₁ N ρ)
  let g₀ := trim C (block K Q f u₀ N ρ p n₀)
  suffices he : Exact h hi hp Q f u₁ u₀ g₁ g₀ from
    ⟨g₁,g₀,he,hr.close he (trim_cap hC _) (trim_cap hC _)⟩
  intro x hx hm k
  have hz := h.plan.zone i hi
  let a := mark p b.unit v x k
  have e : TreeJet.Entry.support K (sensor m N ρ j a) ⊆ U :=
    ((hz.foot hx).sensor h.interior).within
  have h₁ : a.1 ∈ U := point_mem (hz.foot hx)
  have h₀ := parent_mem (hz.foot hx) h.interior (reserve hz) (parent_dist hp v x)
  exact ⟨child_eq (f := f) (u₁ := u₁) e h₁ (hr hx hm k).1.upper,
    block_eq (f := f) (u₀ := u₀) (n := n₀) e h₀ (Positive.coarse_point m p v x)
      (hr hx hm k).2.upper⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
