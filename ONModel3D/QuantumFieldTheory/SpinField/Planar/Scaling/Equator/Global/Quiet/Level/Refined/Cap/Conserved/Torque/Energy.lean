module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Torque.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Identity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Physical
import Mathlib.Tactic.Linarith

/-! The actual force has the exact frequency and energy needed by the Ward test. It preserves the measured colour and has odd spatial inversion parity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (Slice Acts Pair velocity exterior)
open Pulse (Place label)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {m : Fin 2} {z : Config 2 1} {y : Config 2 2} {R : Tensor} {i : Fin 2}
    {V : Family (Space G Δ)} {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


variable {k : ℕ} {q : ℝ} (s : System Q Δ)

theorem measured (hd : d = (k:ℝ)+2)
    {T : Family (Primary G₀ Δ d)} (H : Slice G₀ Δ d (fun i j => (T i j).val))
    {u : Space G₀ Δ} {p : Point 2} (ha : Acts G₀ Δ d (fun i j => (T i j).val) m
      (fun _ => p) u) (s : System Q Δ) :
    u ∈ Pulse.law G₀ Δ k m := by
  subst d
  exact Pulse.measured H ha s

variable {v : Primary (magneticExtension (normalizedKernel Q)) Δ (q+1)}
local notation "A" => Shell.Motion.angle (Shell.base s (q+1))
local notation "T₁" => panel A q v
local notation "P" => Flux.rows T₁

theorem source (h : Spectrum Q Δ) (hk : 2 ≤ k) (hq : q = (k:ℝ)+1)
    (he : (A).C v = (q*(q+1)) • v) (hz : (A).Z v = 0)
    (hv : spatial G₀ Δ (-1) v.val = v.val)
    (hm : v.val ∈ Visibility.monochrome Q Δ)
    (H : Slice G₀ Δ (q+1) P)
    {u : Space G₀ Δ} {p : Point 2} (ha : Acts G₀ Δ (q+1) P m (fun _ => p) u)
    (hn : u ≠ 0) : Odd k ∧ Pulse.Identity G₀ k m := by
  let := Ward.Spin.finite s (q+1)
  have hu := ha.force s.geometry.conformal s.geometry.bounded H
  rw [show Δ+(q+1)-2 = Δ+k by linarith only [hq]] at hu
  let z : Grade.level G₀ Δ (Δ+k) := ⟨u,hu⟩
  have hw : z.val ∈ Pulse.law G₀ Δ k m :=
    measured (T := T₁) (by linarith only [hq]) H ha s
  have hc : z.val ∈ Ray.channel G₀ Δ m :=
    Color.action s h (Color.panel_mono s hm q) ha
  have hp : z.val ∈ Color.parity Q Δ (-1) := Shell.force_odd (s := s) (q := q) hv ha
  have hr : Shell.Represents (Shell.constant s (q+1)) m (Shell.force A q v p) z.val :=
    (Shell.contract_force s q v p).represents ha
  have hs : (Shell.constant s (q+1)).motion.angle.C (Shell.force A q v p) =
      ((k:ℝ)*(k+1)) • Shell.force A q v p := by
    have h' := Shell.force_spin A he hz p
    rw [show q-1=(k:ℝ) by linarith only [hq]] at h'
    exact h'
  exact Pulse.force s h hk hw hc hp (fun h => hn (congrArg Subtype.val h)) (hr.spin hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque
end
