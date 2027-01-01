module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At every sufficiently deep sample, the physical inputs and all
parameter controls hold simultaneously for the allowed moving units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}

open Moment.Stamp (Fine margin)


variable {S : LatticeFamily} {ψ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hψ : ψ ≠ 0}
    {s₀ : Scene hν hS hψ} {T₀ : Design ν s₀.initial.g}


def Stages (s : Scene hν hS hψ) (τ : Rates) {T : Design ν s.initial.g}
    (X : Choice T m p C) (H : ℝ) (z : Peak.Sample) :=
  let M := s.depth z.L z.R z.j
  let F := s.frame τ z.L z.R z.j
  ∀ B > (0:ℝ), |log B| ≤ margin τ M → Stage F X τ M B (s.size z) z.ν H

theorem stages (h : Fine τ s₀.initial.g T₀.Y.μ T₀.e T₀.Y.σ (ratioCost m))
    (hp : p ∈ Ioc (0:ℝ) T₀.e) :
    ∃ C ≥ (1:ℝ), ∃ X : Choice T₀ m p C, ∃ H ≥ (1:ℝ), s₀.Deep (Stages s₀ τ X H) := by
  obtain ⟨C,hC,hh⟩ := Moment.physical (H₀ := T₀.Y) h.toSetup hp.1
  obtain ⟨X⟩ := choose T₀ m hp hC
  obtain ⟨H,hH,ε,hε,N,hd⟩ := drift s₀ τ m (slopeRate_pos m) hp.1
  obtain ⟨η,hη,P,hP⟩ := hh (threshold X)
  have he : ∀ᶠ M in atTop, 5 ≤ margin τ M ∧ X.Z ≤ horizon τ M :=
    (h.margin_tends.eventually_ge_atTop _).and ((horizon_tends h).eventually_ge_atTop _)
  obtain ⟨ξ,hξ,Q,hQ⟩ := Stamp.deep_event s₀ he
  refine ⟨C,hC,X,H,hH,min ε (min η ξ),lt_min hε (lt_min hη hξ),max N (max P Q),?_⟩
  intro z hz hn hv
  obtain ⟨h₁,h₂,h₃⟩ := show N ≤ z.depth ∧ P ≤ z.depth ∧ Q ≤ z.depth from
    (and_congr_right fun _ => max_le_iff).mp (max_le_iff.mp hn)
  obtain ⟨h₄,h₅,h₆⟩ := show z.ν ≤ ε ∧ z.ν ≤ η ∧ z.ν ≤ ξ from
    (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp hv)
  obtain ⟨hm,ht⟩ := hQ z hz h₃ h₆
  obtain ⟨hs,hu⟩ := hP z hz h₂ h₅
  intro B hb hl
  exact stage h hm ht hb hl hH (hd z hz h₁ h₄) hs hu

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
