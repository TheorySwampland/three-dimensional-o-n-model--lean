module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Ledger

/-! Check coverage and the right inverse at every individual wall on the common selection visit. -/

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

theorem visit_wall (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * A)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C E B i (leftEnd i) (rightEnd i))
    (hh : b.hi < R.val) (hx : Diagram.Valid A B x) :
    ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ,
      CoveredWalls b R B (time s₀ ℓ n) x ∧ Charged hν b e R B M C E (time s₀ ℓ n) x := by
  have hB₀ : (0:ℝ) < B := (sq_nonneg A).trans_lt hB
  obtain ⟨r,hr⟩ := fixed_scope hB₀ x
  have ht := Cut.Lattice.window b.left (s₀ := s₀) hw hc inf_le_left hℓ hA hB hR hRA hh r
  have hu := Wall.visit_chains hν hS hp hℓ hβ hH hv hw hc (Nat.cast_pos.mp hB₀) hM hC hU hE r
  filter_upwards [ht,hu,Wall.depth_one hw hc] with n hn hu' hl
  have hw' := hr _ hl
  refine ⟨(hn x hx hw').2,fun i j hj => ?_⟩
  have hi := hw' (.inr i)
  rw [Diagram.Lattice.size_last] at hi
  exact (hu' _ hi.1 _ hi.2).1 j (Nat.le_of_lt_succ hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
