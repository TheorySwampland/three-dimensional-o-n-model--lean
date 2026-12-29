module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Cone.Flip

/-! The compressed cone sees the common dipole. Its orthogonal
support pairs are tested by the same real insertion polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d e t : ℝ} {x y : Magnetic K Δ}

open Thermal.Dose.Neutral (Acute Dual)
open Thermal.Dose.Neutral.Fourier (Label Cut)
open Double (wedge both skew)
variable {C : ProperCone ℝ (Copies K Δ)} {p : Profile K Δ} {hu : Δ ≤ 3/4}

open Thermal.Dose.Neutral.Dipole (base)
open Double (compressed mem_compressed)

theorem Bottom.rank [FiniteDimensional ℝ (front K Δ e)]
    (h : Bottom K Δ e) (hc : Preserved p hu C) (ha : Acute C)
    (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1) (he : 0 < e)
    (hw : ∀ x ∈ front K Δ e, Dual C (wedge (vacuum K Δ) x) → x ≠ 0 →
      ⟪x,base K Δ⟫_ℝ ≠ 0)
    (hp : ∀ i : Fin 3, ∀ x ∈ front K Δ e, ∀ y ∈ front K Δ e,
      ⟪x,y⟫_ℝ = 0 → Thermal.Dose.Leg.flip K Δ i y = y →
      (∀ s, 0 < s → s < 1/4 → p.Positive hu s x y) →
      ⟪x,base K Δ⟫_ℝ * ⟪y,base K Δ⟫_ℝ = 0) :
    Module.finrank ℝ (front K Δ e) ≤ 1 := by
  let E := front K Δ e
  have hE (i : Fin 3) (v) (hv : v ∈ E) := h.turn p i hv
  obtain ⟨R,hR⟩ := Double.compressed_axis p.geometry hE hc.turn
  have h0 : ∀ y ∈ E, ⟪y,vacuum K Δ⟫_ℝ = 0 := fun _ hy => (centered_iff.mp hy.1).2
  refine R.rank (Double.acute_compressed ha hv h0)
    (turns_fixed p.geometry hE R hR) ?_ ?_
  · intro x hx hn
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hw x.val x.property (h.dual hc hv he hx) (fun hz => hn (Subtype.ext hz))
  intro i x y hx hy hxy _ hy'
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hp i x.val x.property y.val y.property hxy
    ((hR i y).symm.trans (congrArg Subtype.val hy'))
    (hc.support (h.dual hc hv he hx) (mem_compressed.mp hy))

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
