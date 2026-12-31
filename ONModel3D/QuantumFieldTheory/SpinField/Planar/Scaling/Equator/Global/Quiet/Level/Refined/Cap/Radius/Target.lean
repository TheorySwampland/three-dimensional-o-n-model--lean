module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Location
import Mathlib.Tactic.Linarith

/-! The three middle disks have both duality tests on almost
every vertical slice. Their centres and radii are taken in the same
chart as the measured primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric Filter MeasureTheory
open Loop.Time
open Cell (Dilates InteriorExact ExteriorExact envelope)
open Physical (thickness hull)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {κ : ℝ}

structure Target (M : Set ℂ → VonNeumannAlgebra H) (κ : ℝ) (c : ℂ) (b : ℝ) : Prop where
  ratio : κ ∈ Ioo (1:ℝ) 2
  positive : 0 < b
  room : b + dist c 0 < 2
  inside : ball c b ⊆ hull κ
  inner : InteriorExact M (envelope κ) (ball c b)
  outer : ExteriorExact M (envelope κ) (ball c b)

namespace Location

def center : Location → ℂ
  | north => 0
  | south => 0
  | first => 1

def size : Location → ℝ → ℝ
  | north, κ => 1 - thickness κ
  | south, κ => 1 + thickness κ
  | first, κ => thickness κ

variable (j : Location)

theorem disk_eq (κ : ℝ) : j.disk κ = ball j.center (j.size κ) := by
  cases j
  · rfl
  · rfl
  ext z
  change z ∈ Physical.arc 0 0 κ ↔ z ∈ ball (1:ℂ) (thickness κ)
  simp [Physical.arc,UniqueCFT.Entropy.Sweep.ArcLoop.mem,
    UniqueCFT.Entropy.Sweep.ArcLoop.orbit,mem_ball]

theorem positive (hk : κ ∈ Ioo (1:ℝ) 2) : 0 < j.size κ := by
  cases j
  · exact Physical.core_pos hk
  · exact Physical.hull_pos hk
  exact (Physical.gap_one hk).pos

theorem room (hk : κ ∈ Ioo (1:ℝ) 2) : j.size κ + dist j.center 0 < 2 := by
  cases j <;> simp only [size,center,dist_zero_right,norm_zero,norm_one] <;>
    linarith only [Cell.hull_small hk,(Physical.gap_one hk).pos]

theorem inside (hk : κ ∈ Ioo (1:ℝ) 2) : ball j.center (j.size κ) ⊆ hull κ := by
  rw [← disk_eq]
  cases j
  · exact subset_closure.trans (Physical.core_inside hk)
  · exact Subset.rfl
  exact (Cell.Family.arc 0 0).inside κ hk

variable [TopologicalSpace.SeparableSpace H]

theorem targets (q : Lower.Source G τ V) (hd : Dilates G) (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch → ∀ i : Location,
      let u := Loop.Ratio.radius (θ,r)
      Target (Table.net G (θ,r)) u i.center (i.size u) := by
  filter_upwards [Cell.almost_caps q hd θ,Cell.almost_family (Cell.Family.arc 0 0) q hd θ]
    with r hc ha hz i
  have hk := ratio_mem hz
  have hs := orbit_pos hz
  refine ⟨hk,i.positive hk,i.room hk,i.inside hk,?_,?_⟩
  · rw [← disk_eq]
    cases i
    · exact (hc hz).core_in
    · exact (hc hz).hull_in
    exact ha hz
  apply (Cell.exterior_scaled hs (hd _ hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mpr
  exact Radius.disk q hd (Cell.chart_pos hk) (i.positive hk)
    ((i.inside hk).trans (subset_closure.trans (Cell.hull_inside hk)))

end Location
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
end
