module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Screen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one open neighborhood for a prescribed screening exponent.
The condition persists when further observables shrink the neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile (law_width)
open Equator.Quiet.Profile.Shield (Screened)
open Stress.Fixed.Gap.Report (unit)

def Well (s : Scene hν hS hp) (m : ℕ) :=
  ∃ K > (0:ℝ), ∃ N₀ : ℕ, ∀ q : ℕ, 2 ≤ q →
    ∃ C > (0:ℝ), ∀ d : ℕ, 1024^2*q ≤ d → ∀ N ≥ N₀,
      (∀ L : ℕ, q*N ≤ L → L ≤ d*N → series ν S p (log L) ∈ s.O) →
      ∀ δ : ℝ, K * (unit ν N)⁻¹ ≤ q * δ →
      ∀ a : Site → ℝ, 0 ≤ a → (∀ x ∈ box (d*N) \ box (2*(q*N)), δ ≤ a x) →
      ∀ᶠ Ω : Finset Site in atTop, Screened Ω a (q*N) (d*N) (C / (d:ℝ)^m)

theorem Well.narrow (h : Well s m) (V : Set (FieldLaw 2)) (ho : IsOpen V) (hv : s.F ⊆ V) :
    Well (s.narrow V ho hv) m := by
  obtain ⟨K,hK,N,h⟩ := h
  refine ⟨K,hK,N,fun q hq => ?_⟩
  obtain ⟨C,hC,hc⟩ := h q hq
  have hi := s.narrow_subset (ho := ho) (hv := hv)
  exact ⟨C,hC,fun d hd n hn he => hc d hd n hn fun i hl hu => hi (he i hl hu)⟩

theorem near (s : Scene hν hS hp) (m : ℕ) :
    ∃ (V : Set (FieldLaw 2)) (ho : IsOpen V) (hv : s.F ⊆ V), Well (s.narrow V ho hv) m := by
  have he : IsCompact s.F := (quiet_family hν hS hp s.ready).2.1
  obtain ⟨K,hK,V,ho,hv,N,h⟩ :=
    Equator.Quiet.Profile.Shield.screen hν hS hp s.primary he m
  refine ⟨V,ho,hv,K,hK,max 1 N,fun q hq => ?_⟩
  obtain ⟨C,hC,hc⟩ := h q hq
  refine ⟨C,hC,fun d hd n hn hu => hc d hd n ((le_max_right ..).trans hn) (fun i hl hr => ?_)⟩
  have hi : 0 < i := lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < n)) hl
  rw [law_width hi]
  exact (hu i hl hr).1.2

def Wide (s : Scene hν hS hp) (m : ℕ) (b : ℝ) :=
  s.Uniform fun r _ => ∃ C ≥ (1:ℝ), ∃ R₀ ≥ (1:ℝ), s.Late fun z =>
    let M := s.depth z.L z.R z.j
    ∀ F : Frame, F.ν = ν → |F.t-z.j| ≤ M/4 → F.ρ ∈ Ioc (0:ℝ) 1 →
    ∀ R ≥ R₀, ∀ A ≥ (1:ℝ), R*A ≤ exp (r.b_f*M) →
      ∀ B f, PositiveSource f B → (∀ y, ‖y‖ ≤ 6*R*A → b ≤ f y) →
        Placement F A R b C m f

def Screens (s : Scene hν hS hp) (m : ℕ) (b : ℝ) :=
  s.Uniform fun r _ => ∃ C ≥ (1:ℝ), ∃ R₀ ≥ (1:ℝ), s.Late fun z =>
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    ∀ R ≥ R₀, ∀ A ≥ (1:ℝ), R*A ≤ exp (r.b_f*M) →
      ∀ B f, PositiveSource f B → (∀ y, ‖y‖ ≤ 6*R*A → b ≤ f y) →
        Placement F A R b C m f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
