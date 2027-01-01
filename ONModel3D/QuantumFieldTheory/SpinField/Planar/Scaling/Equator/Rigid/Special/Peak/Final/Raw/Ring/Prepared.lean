module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform angular parameters for every sufficiently deep visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Raw.Radial (Data)
open Peak (Sample)

variable {δ C₀ n : ℝ} {z : Sample}

def Active (s : Scene hν hS hp) (r : Rates) (z : Sample) (m : ℕ) (C K ε : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (exp (-(angularDepth s r z))) (exp (angularDepth s r z)),
    ∀ η > (0:ℝ), (visit s r z t σ η).Valid ∧ (visit s r z t σ η).ready C K ε (s.size z) m

def Prepared (s : Scene hν hS hp) (m : ℕ) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∀ r, s.Room r δ C₀ → ∃ C ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ ε > (0:ℝ), ∀ n : ℝ,
      ∃ N : ℝ, ∃ ξ > (0:ℝ), ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) →
        N ≤ z.depth → z.ν ≤ ξ → n ≤ angularDepth s r z ∧ Active s r z m C K ε

def PreparedAt (s : Scene hν hS hp) (m : ℕ) (C : ℝ) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∀ r, s.Room r δ C₀ → ∃ K ≥ (1:ℝ), ∃ ε > (0:ℝ), ∀ n : ℝ,
      ∃ N : ℝ, ∃ ξ > (0:ℝ), ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) →
        N ≤ z.depth → z.ν ≤ ξ → n ≤ angularDepth s r z ∧ Active s r z m C K ε

theorem PreparedAt.forget (h : PreparedAt s m C) (hc : 1 ≤ C) : Prepared s m := by
  obtain ⟨δ,hδ,C₀,h₀,U,hu,hf,h⟩ := h
  exact ⟨δ,hδ,C₀,h₀,U,hu,hf,fun r hr => ⟨C,hc,h r hr⟩⟩

def PricesAt (s : Scene hν hS hp) (m : ℕ) (C : ℝ) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
      ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), FixedEstimate s r O m C K ε κ N ξ

theorem prepared_at (h : PricesAt s m C) : PreparedAt s m C := by
  obtain ⟨δ,hδ,C₀,h₀,ε,hε,O,ho,hf,h⟩ := h
  refine ⟨min δ (1/2000),⟨lt_min hδ.1 (by norm_num),(min_le_left ..).trans hδ.2⟩,
    C₀,h₀,O,ho,hf,?_⟩
  intro r hr
  obtain ⟨K,hK,N,ξ,hξ,hh⟩ := h (1/40) (by norm_num) r
    (Scene.relax hr (min_le_left ..) le_rfl)
  refine ⟨K,hK,ε,hε,?_⟩
  intro n
  obtain ⟨η,hη,M,hM⟩ := depth_large s hr.annulus.1 (max 1000 n)
  refine ⟨max N (max M s.threshold),min ξ η,lt_min hξ hη,?_⟩
  intro z hz hO hd hx
  obtain ⟨hN,hD⟩ := max_le_iff.mp hd
  obtain ⟨hm,hT⟩ := max_le_iff.mp hD
  have hb := hM z hz hm (hx.trans (min_le_right ..))
  change max 1000 n ≤ angularDepth s r z/100 at hb
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
  have h₃ : 1000 ≤ angularDepth s r z := by linarith only [h₁]
  refine ⟨by linarith only [h₁,h₂],?_⟩
  intro t ht σ hσ κ hκ
  exact ⟨valid (min_le_right ..) hr hz hT h₃ ht hσ hκ,
    ready (min_le_right ..) hr hh hz hO hN (hx.trans (min_le_left ..)) h₃ κ ht hσ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
