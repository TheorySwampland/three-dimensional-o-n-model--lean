module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Torque.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Action
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! An inversion-even torque on a magnetic component takes equal values on the antipodal configurations. The summed Ward law therefore forces it to vanish. -/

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


local notation "hn" => (by simp : Matrix.transpose (-1:Tensor) * (-1) = 1)

theorem reflected (hc : G.IsConformal (fun _ => Δ)) (hz : Good z)
    (ha : Acts G Δ d V m (velocity R 0) w) (hw : spatial G Δ (-1) w = w) :
    charge G Δ d V m R (reverse z) = charge G Δ d V m R z := by
  have hm := spatial_inner hc hn w (state G Δ (label m 1) z)
  rw [hw,spatial_state hc hn _ hz] at hm
  change ⟪w,state G Δ (label m 1) (reverse z)⟫ = _ at hm
  rw [ha _ (rev_good hz),ha _ hz,Pulse.label_cons] at hm
  have hf : radialFactor Δ (reverse z) = radialFactor Δ z :=
    congrArg Inv.inv (Stress.Insertion.Radial.Mirror.size_frame Δ hn z)
  change radialFactor Δ (reverse z) * charge G Δ d V m R (reverse z) =
    radialFactor Δ z * charge G Δ d V m R z at hm
  rw [hf] at hm
  exact mul_left_cancel₀ (inv_ne_zero (size_pos Δ hz).ne') hm

variable (s : System Q Δ) (h : Spectrum Q Δ)
    (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ d))
local notation "P" => Flux.rows T

include s h in
theorem vanish (H : Slice G₀ Δ d P) (hd : 2 ≤ d)
    (ht : ∀ i j, (T i j).val ∈ Visibility.monochrome Q Δ)
    (hf : ∀ p : Point 2, Flux.Pair G₀ Δ d P m (fun _ => p))
    (hR : R.transpose = -R) {u : Space G₀ Δ}
    (ha : Acts G₀ Δ d P m (velocity R 0) u) (hu : spatial G₀ Δ (-1) u = u) :
    Flux.Pair G₀ Δ d P m (velocity R 0) := by
  intro l z hz
  by_cases he : l 0 = m
  · have hl : l = label m 1 := by funext i; fin_cases i; exact he
    rw [hl,Pulse.label_cons]
    have hm := balance s T H hd hf hz hR
    rw [reflected s.geometry.conformal hz ha hu] at hm
    change charge G₀ Δ d P m R z = 0
    linarith only [hm]
  exact Color.charge s h ht he z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque
end
