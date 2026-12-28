module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-! The ordinary magnetic L² space of any ball maps contractively to
the magnetic point-word Hilbert space. The same linear map works for
every exterior experiment, including products with overlapping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic)
open Insertion.Radial (state)
open Stress.Geometry

variable {a b : Block}

open Scaling.FirstZero (RegularLaw)
open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem reflected_isometry (hm : HasProducts μ) (hc : ConformalLaw μ Δ)
    (x : Point 2) (r : Spacing) (a b : Atom) :
    ⟪reflected hm Δ x r a,reflected hm Δ x r b⟫ = ⟪placed hm Δ x r a,placed hm Δ x r b⟫ := by
  rw [reflected, reflected, placed, placed,
    place_inner hm hc (a.property.1.invert Δ).compact (b.property.1.invert Δ).compact,
    invert_inner hm hc a.property.1 b.property.1,
    place_inner hm hc a.property.1.compact b.property.1.compact]

theorem cross (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (hl : ConformalLaw μ Δ) (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (x : Point 2) (r : Spacing) (a b : Atom) :
    ⟪radial K Δ a.val,radial K Δ b.val⟫ = ⟪placed hm Δ x r a,reflected hm Δ x r b⟫ := by
  rw [placed, reflected, place_inner hm hl a.property.1.compact (b.property.1.invert Δ).compact,
    real_inner_comm, radial_inner hm h hc b.property a.property, real_inner_comm]

theorem regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : RegularLaw μ :=
  RegularLaw.of_limit (Scaling.FirstZero.law_regular hν hS z) h.convergence

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (x : Point 2) (r : Spacing)

theorem total (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (x : Point 2) (r : Spacing) :
    localSpace μ x r.val =
      (Submodule.span ℝ (Set.range (placed hm Δ x r))).topologicalClosure :=
  placed_total (regular hν hS h) h.moments Δ x r

def contraction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (x : Point 2) (r : Spacing) :
    localSpace μ x r.val →L[ℝ] Magnetic K Δ :=
  Packet.linear (total hν hS h hm x r) (fun a : Atom => radial K Δ a.val)

theorem contraction_norm (P : localSpace μ x r.val) :
    ‖contraction hν hS h hm x r P‖ ≤ ‖P‖ :=
  Packet.linear_norm (V := fun a : Atom => radial K Δ a.val) (total hν hS h hm x r) (reflected_isometry hm h.covariance x r)
    (cross hm h.moments h.covariance (magneticExtension_conformal hν hS h) x r) P

theorem contraction_atom (P : localSpace μ x r.val) (ha : Interior a)
    (hp : (P : Space μ) = raw hm (a.place Δ r x)) :
    contraction hν hS h hm x r P = radial K Δ a :=
  Packet.single (total hν hS h hm x r) (reflected_isometry hm h.covariance x r)
    (V := fun a : Atom => radial K Δ a.val)
    (cross hm h.moments h.covariance (magneticExtension_conformal hν hS h) x r) P ⟨a,ha⟩ hp

theorem contraction_inner (P : localSpace μ x r.val) (hb : Interior b) :
    ⟪(P : Space μ), raw hm ((b.invert Δ).place Δ r x)⟫ =
      ⟪contraction hν hS h hm x r P,radial K Δ b⟫ := by
  have he := cross hm h.moments h.covariance (magneticExtension_conformal hν hS h) x r
  exact Packet.test (V := fun a : Atom => radial K Δ a.val) (total hν hS h hm x r)
    (reflected_isometry hm h.covariance x r) he P (fun a => (he a ⟨b,hb⟩).symm)

include hν hS h in
theorem realizes {P : Space μ} (hp : P ∈ localSpace μ x r.val) :
    ∃ V : Magnetic K Δ, ‖V‖ ≤ ‖P‖ ∧ ∀ b : Block, Interior b →
      ⟪P,raw hm ((b.invert Δ).place Δ r x)⟫ = ⟪V,radial K Δ b⟫ :=
  ⟨_, contraction_norm hν hS h hm x r ⟨P,hp⟩,
    fun _ hb => contraction_inner hν hS h hm x r ⟨P,hp⟩ hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end
