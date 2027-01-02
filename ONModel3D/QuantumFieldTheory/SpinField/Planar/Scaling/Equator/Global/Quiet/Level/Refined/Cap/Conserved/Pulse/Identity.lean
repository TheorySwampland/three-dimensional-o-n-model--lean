module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Source

/-! A nonzero higher-spin force imposes one precise complex differential identity on every separated same-component magnetic correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective size_frame)
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (kernel move exterior)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {n k : ℕ} {m : Fin 2} {y : Config 2 (n+1)}
    {i : Fin (n+1)} {B : Tensor} {p : Point 2}
    {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


def Identity (G : ScalarStressKernel 2 (Fin 2)) (k : ℕ) (m : Fin 2) : Prop :=
  ∀ {n : ℕ} (y : Config 2 (n+1)), Function.Injective y → (∀ i, y i ≠ 0) →
    (∑ i, derivative G k m y i) = 0

theorem identity (hc : G.IsConformal (fun _ => Δ)) {u v : Space G Δ}
    (hu : u ∈ law G Δ k m) (hv : v ∈ law G Δ k m) (h : Ray.Symbol hc m k u v) :
    Identity G k m := by
  classical
  intro n y hy hn
  let a (i) := Classical.choice (exists_place hy i)
  have he (i) := term_eq hc h hy (a i)
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Complex.ofReal_sum,
    hu y hy hn a,hv y hy hn a,Complex.ofReal_zero,mul_zero,add_zero]

theorem force (s : System Q Δ) (h : Spectrum Q Δ) (hk : 2 ≤ k)
    {z : Grade.level G₀ Δ (Δ+k)} (hw : z.val ∈ law G₀ Δ k m)
    (hc : z.val ∈ Ray.channel G₀ Δ m) (hp : z.val ∈ Color.parity Q Δ (-1))
    (hn : z ≠ 0)
    (he : (Grade.action s.geometry.conformal s.geometry.bounded (Δ+k)).C z =
      ((k:ℝ)*(k+1)) • z) :
    Odd k ∧ Identity G₀ k m := by
  obtain ⟨ho,u,hu,v,hv,hs⟩ := transfer s h hk hw hc hp hn he
  exact ⟨ho,identity s.geometry.conformal hu hv hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse
end
