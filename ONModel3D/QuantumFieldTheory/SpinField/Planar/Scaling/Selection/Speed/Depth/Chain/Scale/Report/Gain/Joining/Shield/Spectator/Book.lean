module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.VisitWall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Template
import Mathlib.Tactic.Linarith

/-! The actual compact templates give one set of bounds on a single sequence for every fixed valid drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open QFTInfra.Foundation (Point Config radius)
open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Network.Diagram (Shape Data Leg Branch Chain size first)
open Equator.Rigid (axialUnit normalizedKernel Growth)
open Cut (Atom label)
open scoped Topology Classical
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s : Shape} {x : Data s} {B : ℕ} {A Δ ε : ℝ} {R τ : Spacing} {t : ℕ → ℝ}
open Network.Flow Network.Flow.Mark
variable {hν : IsFreeBoundaryState betaChi ν}
  {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {T : ℝ}

open Mark.Book (key)
variable {κ : Type} [Fintype κ] {F : Frame κ}
    {b : Book κ} {D : Module.End ℝ (κ → ℝ)}

open Network.Eliminate (low)
open Cut.Lattice (wall Covered)
variable {d M C E : ℝ} [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)}

local notation "leftEnd" => Short.inner hν R b.unit b.base b.left
local notation "rightEnd" => Short.outer hν R b.unit b.base b.right

open Meet.Weight (actual)
variable {U : Set (FieldLaw 2)} {s₀ ℓ β q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

variable {N : ℕ → ℕ} {K V D₀ : ℝ} {X : Family → ℝ}

theorem book (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * A)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C E B i (leftEnd i) (rightEnd i))
    (hQ : Q ∈ clusterLaws ν S p) (hr : R.val < 1/2) (hh : b.hi < R.val)
    (hu : b.unit.val ≤ 1) (hq : (B:ℝ)^(-E) ≤ q)
    (hN : Tendsto N atTop (Depth.visit ν S p Q s₀ ℓ)) :
    ∃ D₀ ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ V ≥ (0:ℝ), ∀ {s : Shape} (x : Data s),
      Diagram.Valid A B x → ∀ᶠ n in atTop,
      (∃ h : Tree.Fits R (time s₀ ℓ (N n)) A B x, Series hν e leftEnd rightEnd h K V D₀ q) ∧
      CoveredWalls b R B (time s₀ ℓ (N n)) x ∧
      Charged hν b e R B M C E (time s₀ ℓ (N n)) x := by
  obtain ⟨V,hV,ht⟩ := templates hν R hh hr hu b.base e b.left b.right
  obtain ⟨D₀,hD,K,hK,h⟩ := series hν hS hp hQ hℓ hβ hH hv hw hc hA hB hR hRA hM hC hU hq hE ht
  refine ⟨D₀,hD,K,hK,V,hV,fun x hx => ?_⟩
  exact hN.eventually <| (fixed_series ((sq_nonneg A).trans_lt hB) hw hc h hx).and
    (visit_wall hS hp hℓ hβ hH hv hw hc hA hB hR hRA hM hC hU hE hh hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
