module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Odd
import Mathlib.Tactic.Linarith

/-! A nonzero constant-velocity response forces the full magnetic derivative to obey all the same exact Ward sums, and the order must be odd. -/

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


variable (s : System Q Δ) (h : Spectrum Q Δ)
local notation "K" => (k:ℝ)+2
local notation "A" => Grade.action s.geometry.conformal s.geometry.bounded (Δ+k)

theorem measured {V : Family (Primary G₀ Δ K)}
    (H : Flux.Slice G₀ Δ K (fun i j => (V i j).val))
    {u : Space G₀ Δ} (ha : Flux.Acts G₀ Δ K (fun i j => (V i j).val) m (fun _ => p) u)
    (s : System Q Δ) : u ∈ law G₀ Δ k m := by
  intro n y hy hn a
  have he (i : Fin (n+1)) :=
    local_term s.geometry.conformal s.geometry.bounded H ha hy (a i)
  simp only [he]
  exact Exterior.total s V H (by simp [Nat.cast_nonneg]) _ hy hn (Exterior.constant p)
    contDiff_const (Stress.WardFlux.Single.Killing.constant p) (fun i => (a i).captures)

include h in
theorem transfer (hk : 2 ≤ k) {z : Grade.level G₀ Δ (Δ+k)}
    (hw : z.val ∈ law G₀ Δ k m) (hc : z.val ∈ Ray.channel G₀ Δ m)
    (hp : z.val ∈ Color.parity Q Δ (-1)) (hn : z ≠ 0)
    (he : (A).C z = ((k:ℝ)*(k+1)) • z) :
    Odd k ∧ ∃ u ∈ law G₀ Δ k m, ∃ v ∈ law G₀ Δ k m,
      Ray.Symbol s.geometry.conformal m k u v := by
  have hk' : 0 < k := by omega
  let W := law G₀ Δ k m ⊓ Ray.channel G₀ Δ m
  have hr (B : Tensor) (hB : B.transpose * B = 1) (v : Space G₀ Δ) (hv : v ∈ W) :
      spatial G₀ Δ B v ∈ W :=
    ⟨spatial_law s.geometry.conformal hB hv.1,
      Ray.channel_spatial s.geometry.conformal B hB v hv.2⟩
  obtain ⟨u,hu,v,hv,ht⟩ := Ray.transfer s h W inf_le_right hr hk' ⟨hw,hc⟩ hn he
  exact ⟨Ray.odd s h hk' hc hp hn he,u,hu.1,v,hv.1,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse
end
