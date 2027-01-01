module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Center

/-! Keep translated and ordinary estimates together on the
single filter of all sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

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
open Integrability (Reliable)

structure Located (l : Filter ℕ) (L : ℕ → ℕ) (Z : ℕ → Letters A)
    (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) : Prop where
  top : Tendsto L l atTop
  fixed : ∀ s, Homogeneous (Z s)
  positive : ∀ s U x, 0 < entries (Z s) U x
  reliable : Reliable l Z χ
  local_bound : ∀ n, ∃ u : ℕ, ∀ t : ℕ, ∃ k : ℕ, 2 ≤ k ∧
    ∀ B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      Local (Z s) k t u B (L s) (gain δ (L s)) (χ s n x)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem Space.located (h : Space V g w Z D hκ r f S χ J)
    (hw : PositiveScale g w) (hj : Common g w J) (hl : l ≤ g)
    {α : ℕ → ℝ} (hp : PositiveScale l α)
    (ho : window α =O[l] fun s => (actual w J s:ℝ)) :
    Located (sections l w J) (fun k => length α (base k)) (fun k => Z (row k))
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
  have h₃ : ∀ᶠ k in sections l w J, chain Z (a (row k)) (R (row k)) = Z (row k) := by
    filter_upwards [hy.eventually h.positions] with k hk
    rw [chain,hk]
  have h₄ : Frame (sections l w J) (fun k => length α (base k))
      (fun k => R (row k)) (fun k => S (row k)) (fun k => chain Z (a (row k)))
      hκ V.interior hν η := by
    refine ⟨sections_top hp,sections_room hp hl ho hr,
      hy.eventually (hL.mono fun _ h => h.2.2),fun _ _ => hz _,fun _ _ => hh _,hm,hR,?_⟩
    filter_upwards [hy.eventually he,hy.eventually he'] with k hu hv i hi
    exact ⟨hu i hi,hv i hi⟩
  refine ⟨h₄.top,fun _ => hh _,fun _ => positive (hz _) hκ,
    Integrability.reliable (F := fun k => H (row k)) h₂ h₃,fun n => ?_⟩
  obtain ⟨v,hv⟩ := series h₄ (pull_series hs hy) h₂ n
  refine ⟨v,fun t => ?_⟩
  obtain ⟨j,hj,hv⟩ := hv t
  refine ⟨j,hj,fun B δ hδ => ?_⟩
  filter_upwards [hv B δ hδ,h₃] with k hk hk' x hx
  rw [← hk']
  exact hk x hx (R (row k)) ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
