module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! A single finite mesh resolves the three concentric circles and all radial cuts of both the original and the auxiliary spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

open Refined.Congruence (LevelIndex disk straight_rule large)
open Refined.Section (Axis Radials)
open Refined.Reading (axisCenter)
open scoped Classical

theorem fixture [TopologicalSpace.SeparableSpace H] (h : State G y s)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (g : Pair W u c b δ i o) (ha : 0 < a) (hd : 2*a ≤ δ) (hm : 0 < d) :
    ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (L : γ → Set ℂ) (l : Finset (Finset γ) → ℝ),
      Fixture W y G.vacuum u c b δ i o a L l ∧ Radials (envelope u) L d := by
  let F : (Fin 3 ⊕ LevelIndex d) → Set ℂ :=
    Sum.elim ![ball c i,ball c b,ball c o]
      (fun j => disk (envelope u) id d (axisCenter j.1) j.2.val)
  have hv := g.target.ratio
  have hv' := straight_rule hv
  have hr : ∀ j, Cap.Window u (F j) := by
    rintro (j|⟨l,j⟩)
    · fin_cases j
      · exact ⟨isOpen_ball,(ball_subset_ball (g.cuts.lower.trans g.cuts.upper).le).trans g.room,
          Circles.ball c g.cuts.pos⟩
      · exact ⟨isOpen_ball,(ball_subset_ball g.cuts.upper.le).trans g.room,
          Circles.ball c g.target.positive⟩
      exact ⟨isOpen_ball,g.room,Circles.ball c (g.target.positive.trans g.cuts.upper)⟩
    apply hv'.window hv hm
    fin_cases l <;> simp [axisCenter,Axis]
  have hh := h.net.placed h.scale
  have hc : Cell.Chart W (envelope u) F := ⟨hh,isOpen_ball,isBounded_ball,
    fun j => (hr j).open_set,fun j => (hr j).inside,fun j => (hr j).circles.seam hh isClosed_frontier⟩
  obtain ⟨K,l,w⟩ := Cap.build h hΩ hv hy ho ha
    (by linarith only [g.small,hd,ha]) hc (fun j => (hr j).circles)
  refine ⟨Reading.Labels 1 a K ⊕ (Fin 3 ⊕ LevelIndex d),inferInstance,inferInstance,
    Sum.elim (Reading.overlay 1 u a K) F,l,⟨g,hd,w,w.chart.resolves (.inr (.inl 0)),
    w.chart.resolves (.inr (.inl 1)),w.chart.resolves (.inr (.inl 2))⟩,?_⟩
  intro z hz k
  change Resolves _ _ (disk (envelope u) id d z k)
  by_cases hk : (k:ℝ)*d ≤ 12
  · obtain ⟨j,rfl⟩ := Section.axis_index hz
    have hi : k ≤ ⌊12/d⌋₊ := Nat.le_floor ((le_div_iff₀ hm).mpr hk)
    exact w.chart.resolves (.inr (.inr (j,⟨k,Nat.lt_succ_of_le hi⟩)))
  rw [Congruence.large hv'.toCoordinate hz (lt_of_not_ge hk)]
  exact (Section.full w.chart.open_base _).resolves

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local
end
