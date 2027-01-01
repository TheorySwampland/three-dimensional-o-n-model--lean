module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Center

/-! Apply the multiple estimate at the reference origin for
every one of the simultaneous sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}


open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData MeasuredPair StationaryPair)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers Exchange valid_along)
open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen fixedEigen_finite)
open NonGaussian MvPowerSeries

variable {V : Model Q Δ m A} {f : ℕ → Layers A} {c : ℝ}
    {T : LatticeFamily} {p : RealTest}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}




open Meet.Weight (actual)
open Offset (Space sections sections_top sections_room sections_move pull_series pull_strong
  base row length Frame gain)

def Anchor (b : ℕ) (l : Filter ℕ) (L : ℕ → ℕ) (Z : ℕ → Letters A)
    (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) : Prop :=
  (∀ B : ℕ, ∀ᶠ s in l, 2*limit B (L s) ≤ S s) ∧
  ∀ n B : ℕ, ∀ δ : ℝ, ∃ k c : ℕ, 2 ≤ k ∧ ∀ D : ℕ, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    ∀ t ∈ Set.Icc (c*L s) (D*L s),
      Drift.Change (Z s) (b^t) k (limit B (L s)) B (gain δ (L s)) (χ s n x)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem anchor (h : Space V g w Z D hκ r f S χ J)
    (hw : PositiveScale g w) (hj : Common g w J) (hl : l ≤ g)
    {α : ℕ → ℝ} (hp : PositiveScale l α)
    (ho : window α =O[l] fun s => (actual w J s:ℝ)) :
    Anchor (width m) (sections l w J) (fun k => length α (base k)) (fun k => Z (row k))
      (S := fun k => S (row k)) (fun k => χ (row k)) := by
  obtain ⟨ν,hν,ε,δ,L,W,R,a,hz,hh,h,hr,had,hc,hm,_,hd,u,b,ρ,Y,H,hs,rfl⟩ := h
  have hd₀ := hd (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)
  obtain ⟨η,_,_,_,hη,_,_,_,hR,_⟩ := had.strong.admits.1
  have he := Jet.steps h hh hd₀.backing.coarse hη
  have he' := Jet.steps h hh hd₀.backing.coarse (had.separation hν)
  have hL : ∀ᶠ s in g, 4 ≤ S s ∧ 2*R s ≤ S s ∧ Real.exp (2*R s) ≤ 1+(S s:ℝ) := by
    filter_upwards [h.large] with s hs
    exact ⟨by omega,hs.2⟩
  have h₀ := Bridge.lower h (le_max_right _ _)
  have h₁ := Integrability.prices hs hν hc hm (had.strong.temporal hν)
    (had.strong.spatial hν) h₀.windows hL hR he
  have hy := sections_move hw hj hl
  have h₂ := fun n => pull_strong (h₁ n) hy
  have h₄ : Frame (sections l w J) (fun k => length α (base k))
      (fun k => R (row k)) (fun k => S (row k)) (fun k => chain Z (a (row k)))
      hκ V.interior hν η := by
    refine ⟨sections_top hp,sections_room hp hl ho hr,
      hy.eventually (hL.mono fun _ h => h.2.2),fun _ _ => hz _,fun _ _ => hh _,hm,hR,?_⟩
    filter_upwards [hy.eventually he,hy.eventually he'] with k hu hv i hi
    exact ⟨hu i hi,hv i hi⟩
  have h₅ : Supply (sections l w J) (fun k => length α (base k))
      (fun k => R (row k)) (fun k => S (row k)) (fun k => chain Z (a (row k)))
      hκ V.interior hν η :=
    ⟨h₄,hc,ε,had.strong.temporal hν,had.strong.spatial hν,hy.eventually h₀.windows⟩
  refine ⟨same h₄,?_⟩
  intro n B δ
  obtain ⟨k,c,hk,ht⟩ := series h₅ (pull_series hs hy) h₂ n B δ
  refine ⟨k,c,hk,fun D => ?_⟩
  filter_upwards [ht D,hy.eventually h.positions] with u hu hr x hx t ht
  have hf := hu _ hx (R (row u)) ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩ t ht
  rw [chain,hr] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
