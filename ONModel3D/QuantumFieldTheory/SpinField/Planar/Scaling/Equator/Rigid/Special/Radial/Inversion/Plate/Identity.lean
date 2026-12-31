module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Causal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cutoff

/-! The local time identity and the vacuum inversion formula
suffice on one fixed plane. The commutator tests use arbitrary
smooth vectors on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open WallFilter.Plane (Annular Region opposite)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H}
    {G : Ground H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {v w : H} {r b d e q : ℝ}
    {g : Germ R p (Fin 3)}

local notation "U₀" => time R
local notation "Ω₀" => G.vacuum
local notation "σ₀" => V.conjStarAlgEquiv


namespace Plate

variable (G V g)

structure Identity : Prop where
  region : WallFilter.Plane.Region G (time R) V l
  shift : Shift R
  commute : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v)
  clock : Clock U₀ p
  symmetric : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ
  real : g.Real
  exterior : ∀ {r : ℝ} {A : H →L[ℂ] H} {z v : H}, 0 < r →
    A ∈ smooth U₀ (G.net.alg (near r)) → z ∈ orbit U₀ → v ∈ orbit U₀ →
    ∀ y : ℂ, 4*r ≤ ‖y‖ → Trace.jump g z A v 0 y = 0
  interior : ∀ {b : ℝ} {A : H →L[ℂ] H} {z v : H}, 0 < b →
    A ∈ smooth U₀ (G.net.alg (near b)).commutant → z ∈ orbit U₀ → v ∈ orbit U₀ →
    ∀ y : ℂ, ‖y‖ ≤ b/4 → Trace.jump g z A v 0 y = 0
  time_plate : ∀ {b : ℝ} {A : H →L[ℂ] H} {z : H}, 0 < b →
    A ∈ smooth U₀ (G.net.alg (near b)) → z ∈ orbit U₀ →
    (∫ y, plateAt b y • Trace.jump g z A Ω₀ 0 y) = ⟪z,energy U₀ (A Ω₀)⟫_ℂ
  invert : ∀ {v : H} {y : ℂ}, v ∈ orbit U₀ → V v ∈ orbit U₀ → y ≠ 0 →
    ((‖y‖ ^ 6 : ℝ) : ℂ) * Trace.trace g v Ω₀ 0 y =
      Trace.trace g (V v) Ω₀ 0 ((‖y‖^2)⁻¹ • y)

variable {G V g} (h : Identity (l := l) G V g)

namespace Identity
include h

theorem hermitian (hv : v ∈ orbit U₀) (hw : w ∈ orbit U₀) (y : ℂ) :
    Trace.trace g v w 0 y = conj (Trace.trace g w v 0 y) := by
  have h₁ := (Trace.uniform g h.shift h.commute h.clock h.symmetric hv hw 0).tendsto_at (0,y)
  have h₂ := (Trace.uniform g h.shift h.commute h.clock h.symmetric hw hv 0).tendsto_at (0,y)
  refine tendsto_nhds_unique_of_eventuallyEq h₁ ((Complex.continuous_conj.tendsto _).comp h₂) ?_
  have he (x z : H) (a : ℝ) : Trace.matrix g x z 0 a (0,y) =
      ⟪R (-(0,y)) x, g.op 0 a a (R (-(0,y)) z)⟫_ℂ := by
    rw [Trace.matrix,← (R (-(0,y))).inner_map_map x]
    rw [← h.shift.symm (0,y) (g.op 0 a a _), LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [self_mem_nhdsWithin] with a ha
  change Trace.matrix g v w 0 a (0,y) = conj (Trace.matrix g w v 0 a (0,y))
  rw [he,he,inner_conj_symm,h.real 0 a a ha ha]

theorem fixed : Ω₀ ∈ orbit U₀ := fixed_orbit h.region.fixed

end Identity
end Plate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
