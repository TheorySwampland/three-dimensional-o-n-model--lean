module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Pair
import Mathlib.Tactic.Linarith

/-! Lift two-point vanishing to arbitrary exterior magnetic words by descending from the actual spin and energy of both shell tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter
open Stress (Tensor magneticExtension radialCut)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective frame_good size_frame)
open Stress.WardFlux (radialFactor gate gate_smooth)
open Stress.WardFlux.Single (bell Captures interior_bell)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open StressTensor.Unitarity (Angular)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d e : ℝ} {B : Tensor} {n : ℕ} {a b : Fin 3}
    {x y : Point 2} {z : Config 2 n}
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary (magneticExtension (normalizedKernel Q)) Δ d
local notation "T₀" => Triple.Space (Primary (magneticExtension (normalizedKernel Q)) Δ d)
variable (s : System Q Δ)


open Selection.Network.Flow (Spectrum)
open Stress.WardFlux.Single (localCharge Representation)
open Stress.Visible.Spin (Family)
open Flux (Slice Acts Pair Two velocity)

variable {s}
variable {q : ℝ} {k : ℕ} {v : Primary (magneticExtension (normalizedKernel Q)) Δ (q+1)}
local notation "A" => Motion.angle (base s (q+1))
local notation "V" => Flux.rows (panel A q v)
variable (h : Spectrum Q Δ) (hq : q = (k:ℝ)+2)
    (he : (base s (q+1)).angle.C v = (q*(q+1)) • v)
    (hz : (base s (q+1)).angle.Z v = 0)
    (H : Slice (magneticExtension (normalizedKernel Q)) Δ (q+1)
      (Flux.rows (panel (base s (q+1)).angle q v)))
    (J : Representation (magneticExtension (normalizedKernel Q))
      (Flux.kernel (magneticExtension (normalizedKernel Q)) Δ (q+1)
        (Flux.rows (panel (base s (q+1)).angle q v))) Δ)
include h hq he hz H J

theorem remove_force (m : Fin 2) (p : Point 2)
    (hp : Pair G₀ Δ (q+1) V m (fun _ => p)) (l : Fin n → Fin 2) (hz' : Good z) :
    localCharge (Flux.kernel G₀ Δ (q+1) V) (Fin.cons m l) (Flux.exterior z)
      (fun _ => p) (bell 4 0) = 0 := by
  obtain ⟨w,hw⟩ := Flux.exists_action H J s.geometry.conformal s.geometry.bounded m
    (continuous_const (y := p))
  have hd := hw.force s.geometry.conformal s.geometry.bounded H
  rw [show Δ+(q+1)-2 = Δ+((k+1:ℕ):ℝ) by push_cast; linarith only [hq]] at hd
  have hr := (contract_force s q v p).represents hw
  have hs := kernel_force h he hz (k := k+1) (by push_cast; linarith only [hq])
    (m := m) (p := p) ⟨_,hw.silent hd hp,hr⟩
  exact hw.vanish (hr.unique hs) l hz'

theorem remove_torque (m : Fin 2) (R : Tensor) (hR : R.transpose = -R)
    (hp : Pair G₀ Δ (q+1) V m (velocity R 0)) (l : Fin n → Fin 2) (hz' : Good z) :
    localCharge (Flux.kernel G₀ Δ (q+1) V) (Fin.cons m l) (Flux.exterior z)
      (velocity R 0) (bell 4 0) = 0 := by
  obtain ⟨w,hw⟩ := Flux.exists_action H J s.geometry.conformal s.geometry.bounded m
    (Flux.smooth_velocity R 0).continuous
  have hd := hw.torque s.geometry.conformal s.geometry.bounded hR H
  rw [show Δ+(q+1)-3 = Δ+(k:ℝ) by linarith only [hq]] at hd
  have hr := (contract_torque s q v R).represents hw
  have hs := kernel_torque h he hz (k := k) (by linarith only [hq])
    (m := m) (R := R) ⟨_,hw.silent hd hp,hr⟩
  exact hw.vanish (hr.unique hs) l hz'

theorem central (ht : Two G₀ Δ (q+1) V) : Flux.Central G₀ Δ (q+1) V := by
  intro n m l z hz' R hR p
  have hf := remove_force h hq he hz H J m p (ht.force m p) l hz'
  have hr := remove_torque h hq he hz H J m R hR (ht.torque m R hR) l hz'
  have hF := H.kernel_fields s.geometry.conformal s.geometry.bounded
  change localCharge _ _ (Flux.exterior z) _ _ = 0
  rw [Flux.charge_add hF _ (Flux.exterior_inj hz') (interior_bell hz'),
    hf,hr,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
