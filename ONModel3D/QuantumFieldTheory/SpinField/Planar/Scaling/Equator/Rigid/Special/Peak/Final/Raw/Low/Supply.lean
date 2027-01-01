module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Corollary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Align the neighborhood, visit thresholds and rates from the
three estimates on the lattice moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Raw.Radial (Data)
open Peak (Sample)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B J D E Y Z k V γ δ C₀ : ℝ} {m : ℕ} {z : Sample}

def Supply (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) :=
  ∃ C K ε Y Z D J B V : ℝ, ∃ m : ℕ, 0 < V ∧ 0 < ε ∧ Secant Y Z C D J B K V m ∧
    ∃ N : ℝ, ∃ ξ > (0:ℝ), ∀ z : Sample, s.Valid z →
      (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
      1000 ≤ angularDepth s r z ∧ Active s r z m C K ε ∧
      Account (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) D J B (s.size z)
        (r.b_f*s.depth z.L z.R z.j/100) Y Z m

theorem supply (ha : Final.Moment.MixedAt s) (hb : Final.Moment.Short s)
    (hc : Final.Moment.TrimControl s) :
    ∃ δ ∈ Ioc (0:ℝ) (1/2000), ∃ C₀ ≥ (1:ℝ), ∃ O : Set (FieldLaw 2),
      IsOpen O ∧ s.F ⊆ O ∧ ∀ r, s.Room r δ C₀ → Supply s r O := by
  obtain ⟨C,hC,h⟩ := prices_at ha
  obtain ⟨D,E,hd⟩ := normal
  obtain ⟨C₁,_,Z,hZ,h₁⟩ := hb
  obtain ⟨C₂,_,Y,hY,h₂⟩ := hc
  obtain ⟨k,m,hm⟩ := plan hY hZ hC
  obtain ⟨δ₀,hδ₀,C₀,h₀,O,ho,hf,h⟩ := prepared_at (h m)
  obtain ⟨δ₁,hδ₁,U,hu,hu',h₁⟩ := h₁ D hd.constant
  obtain ⟨δ₂,hδ₂,W,hw,hw',h₂⟩ := h₂ E hd.length m
  refine ⟨min (min δ₀ (1/2000)) (min δ₁ δ₂),⟨lt_min (lt_min hδ₀.1 (by norm_num))
    (lt_min hδ₁.1 hδ₂.1),(min_le_left ..).trans (min_le_right ..)⟩,
    max C₀ (max C₁ C₂),h₀.trans (le_max_left ..),O ∩ (U ∩ W),ho.inter (hu.inter hw),
    subset_inter hf (subset_inter hu' hw'),?_⟩
  intro r hr
  obtain ⟨K,hK,ε,hε,h⟩ := h r (Scene.relax hr
    ((min_le_left ..).trans (min_le_left ..)) (le_max_left ..))
  obtain ⟨B,hB,N₁,ξ₁,hξ₁,h₁⟩ := h₁ r (Scene.relax hr
    ((min_le_right ..).trans (min_le_left ..)) ((le_max_left ..).trans (le_max_right ..)))
  obtain ⟨J,hJ,N₂,ξ₂,hξ₂,h₂⟩ := h₂ r (Scene.relax hr
    ((min_le_right ..).trans (min_le_right ..)) ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨V,hV,hv⟩ := secant hm hJ hB hK D
  obtain ⟨N,ξ,hξ,h⟩ := h 1000
  refine ⟨C,K,ε,Y,Z,D,J,B,V,m,hV,hε,hv,max (max N s.threshold) (max N₁ N₂),
    min ξ (min ξ₁ ξ₂),lt_min hξ (lt_min hξ₁ hξ₂),?_⟩
  intro z hz hO hn hη
  obtain ⟨⟨hN,ht⟩,hN₁,hN₂⟩ := (show (N ≤ z.depth ∧ s.threshold ≤ z.depth) ∧
    N₁ ≤ z.depth ∧ N₂ ≤ z.depth by simpa only [max_le_iff] using hn)
  obtain ⟨hx,hx₁,hx₂⟩ := (show z.ν ≤ ξ ∧ z.ν ≤ ξ₁ ∧ z.ν ≤ ξ₂ by
    simpa only [le_min_iff] using hη)
  obtain ⟨ho',ha'⟩ := h z hz (fun t ht => (hO t ht).1) hN hx
  exact ⟨ho',ha',account hd h₂ h₁ z hz (fun t ht => (hO t ht).2.2)
    (fun t ht => (hO t ht).2.1) hN₂ hN₁ hx₂ hx₁ (Scene.interior hz ht).2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
