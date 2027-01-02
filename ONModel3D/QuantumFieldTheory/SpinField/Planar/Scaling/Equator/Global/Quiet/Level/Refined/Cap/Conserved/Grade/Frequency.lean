module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Frequency.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Detection

/-! At the lowest magnetic twist the one-point test also detects a highest frequency without assuming a Casimir eigenvector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Critical
open Equator.Rigid (normalizedKernel)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
variable {Q : FieldLaw 2} (u : System Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "A" => action u.geometry.conformal u.geometry.bounded

theorem silent_stable (d : ℝ) :
    Ward.Spin.Stable (A d) (silent G₀ Δ d) :=
  fun z hz =>
    ⟨silent_generator u.geometry.conformal u.geometry.bounded (by decide : (0:Fin 3) ≠ 1) z hz,
      silent_generator u.geometry.conformal u.geometry.bounded (by decide : (0:Fin 3) ≠ 2) z hz,
      silent_generator u.geometry.conformal u.geometry.bounded (by decide : (1:Fin 3) ≠ 2) z hz⟩

theorem frequency (h : Spectrum Q Δ) (k : ℕ) {s : ℝ} (hk : (k:ℝ) ≤ s)
    {x : level G₀ Δ (Δ+k)} (hx : x ∈ silent G₀ Δ (Δ+k))
    (he : (A (Δ+k)).X ((A (Δ+k)).X x) = -(s^2) • x) : x = 0 := by
  let := finite (u.finite (Δ+k))
  refine Frequency.inside _ (silent_stable u _) (s := s) ?_ hx he
  intro t ht z hz hc'
  exact silent_zero u.geometry.conformal u.geometry.bounded h.small (bottom h)
    k (hk.trans ht) hz hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
