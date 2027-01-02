module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Spectrum

/-! At any chosen cluster, every nonzero low-twist vector of energy Δ+m and spin at least m is detected by a single magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Critical NonGaussian
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2} (u : System Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)

theorem detected (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (m : ℕ) {s : ℝ} (hs : (m:ℝ) ≤ s) {x : level G₀ Δ (Δ+m)}
    (he : (action u.geometry.conformal u.geometry.bounded (Δ+m)).C x = Triple.weight s • x)
    (hx : x ≠ 0) : ∃ (l : Fin 1 → Fin 2) (y : Config 2 1), Good y ∧
      ⟪x.val,state G₀ Δ l y⟫_ℝ ≠ 0 := by
  have h := Single.spectrum u hν hS hf hQ
  by_contra! hz
  exact hx (silent_zero u.geometry.conformal u.geometry.bounded h.small (bottom h)
    m hs (mem_silent.mpr hz) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
