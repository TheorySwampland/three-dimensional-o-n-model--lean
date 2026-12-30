module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Narrow
import Mathlib.Tactic.Linarith

/-! One eventual bound supplies the ordinary information requirements
on every latitude in the patch. No exceptional disk radii have to be
selected for these finiteness statements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (magnify PlanarLocal)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time Filter
open Physical (north south hull core arc thickness)
open Refined.Cell (envelope chartRadius)
open scoped Pointwise

variable {x Ω : H} {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {κ R s ε : ℝ} {z : ℝ × ℝ}

structure Ordinary (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) : Prop where
  chart : Inside M (envelope κ) x Ω (hull κ)
  ring : FiniteInfo x (M (core κ)) (M (hull κ)).commutant
  ring_vacuum : FiniteInfo Ω (M (core κ)) (M (hull κ)).commutant
  quarter : FiniteInfo x (M (north κ)) (M (south κ))
  quarter_vacuum : FiniteInfo Ω (M (north κ)) (M (south κ))

open UniqueCFT.Geometry (angleWidth angleWidth_pos)

theorem north_nonempty (hκ : κ ∈ Ioo (1:ℝ) 2) : (north κ).Nonempty := by
  refine ⟨UniqueCFT.Entropy.Sweep.ArcLoop.orbit 1 0,UniqueCFT.Entropy.Sweep.ArcLoop.mem.mpr ⟨0,?_,?_⟩⟩
  · exact ⟨le_rfl,by linarith only [angleWidth_pos]⟩
  rw [dist_self]
  exact (Physical.gap_one hκ).pos

variable [TopologicalSpace.SeparableSpace H]

theorem ordinary (q : Lower.Source G τ V) (hf : ExteriorFinite G.vacuum (planeNet G.net))
    (hx : ‖x‖ = 1) (h : Strong.Estimates x (planeNet G.net) 48 (1/200) ε)
    (hz : z ∈ Loop.patch) :
    Ordinary (Table.net G z) x G.vacuum (Loop.Ratio.radius z) := by
  let k := Loop.Ratio.radius z
  have hk := ratio_mem hz
  have hs := orbit_pos hz
  obtain ⟨h₁,h₂⟩ := placed_info q hf hx h hz (Physical.core_pos hk)
    (show 1-thickness k ≤ 2 by linarith only [(Strong.thickness_bounds hk).1])
    (show 1-thickness k+1/4 < 1+thickness k by linarith only [(Strong.thickness_bounds hk).1])
  obtain ⟨h₃,h₄⟩ := placed_info q hf hx h hz (Physical.hull_pos hk) (Cell.hull_small hk).le
    (show 1+thickness k+1/4 < chartRadius k by
      linarith only [Cell.hull_small hk,Cell.chart_large hk])
  have w : Seamless (Table.net G z) :=
    (show Seamless (planeNet G.net) from ⟨q.planar,q.circles⟩).placed hs
  have hi : Apart (Table.net G z (hull k)) (Table.net G z (envelope k)).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact w.planar.isotone (subset_closure.trans (Cell.hull_inside hk))
  refine ⟨⟨h₃.swap hx hi,h₄.swap q.unit hi⟩,h₁,h₂,
    (h.quarter hx q.planar hz le_rfl (by norm_num) le_rfl).1,?_⟩
  have ho : IsOpen (north k) := (Physical.arc_nested ..).opened hk
  exact vacuum_gap (M := planeNet G.net) (A := magnify (orbit z) (north k))
    (B := magnify (orbit z) (south k)) q.unit hf q.planar (ho.smul₀ hs.ne')
    ((north_nonempty hk).image (fun w => orbit z • w)) (Strong.quarter_gap hz le_rfl le_rfl)

theorem eventually_ordinary {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}
    (q : Lower.Source G τ V) (hf : ExteriorFinite G.vacuum (planeNet G.net))
    (hx : ∀ T, ‖ξ T‖ = 1) (h : Strong.Narrow G ξ F Δ) (hΔ : Δ < 3) :
    ∀ᶠ T in atTop, ∀ z ∈ Loop.patch,
      Ordinary (Table.net G z) (ξ T) G.vacuum (Loop.Ratio.radius z) := by
  filter_upwards [h.pole_estimates hΔ zero_lt_one] with T ht z hz
  exact ordinary q hf (hx T) ht hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
