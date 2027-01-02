module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Valued
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Integral
import Mathlib.Tactic.Ring

/-! The two-site calibration in the inserted word is exactly the measured pair of the underlying repeated sensor. The overall scale cancels on each normalized letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine width_combine one)
open Chain.Scale.Report.Gain.Carrier (reader)
open TreeJet (Kernel Model Measured)
open TreeJet.Replace (relocate)
open Meet.Mixing (mean)
open Survey (axis)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : Finset Site} {ψ : RealTest} {e : Tag.Gain} {ξ κ ζ : ℝ} {i : Fin 2}
    {T : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {Q : Sensor (A × Tag.Bits) 0 (combine m L)} {v w : Letters (A × Tag.Bits)}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)}
local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

open UniqueCFT.Report (Law Reads)

omit [MeasurableSingletonClass A] in
theorem label_scale (v : Letters (A × Tag.Bits)) (ζ : ℝ) (D : ℕ) :
    mean v (Lag.pairSites D) (Lag.pairTest (fun i z => ζ * Tag.mark i z) D) =
      ζ^2 * mean v (Lag.pairSites D) (Lag.pairTest Tag.mark D) := by
  simp only [Meet.Mixing.mean,Lag.pairTest,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem measured_pair (hP : Exchange.Reads ν ψ e ξ κ γ P v) (hD : 0 < D) (ζ : ℝ) :
    mean v (Lag.pairSites D) (Lag.pairTest (fun i z => ζ * Tag.mark i z) D) = ζ^2 * mass ν P D := by
  let V := Lag.pairSites D
  let u : ↥V := ⟨0,by simp [V,Lag.pairSites]⟩
  let t : ↥V := ⟨axis D,by simp [V,Lag.pairSites]⟩
  have hne : u ≠ t := by
    intro h
    have he : (0:Site) = axis D := congrArg Subtype.val h
    have hh := congrArg (fun x : Site => ‖x‖) he
    simp only [norm_zero,Magnet.norm_axis] at hh
    exact (Nat.cast_pos.mpr hD : (0:ℝ) < D).ne hh
  have h₁ : Reads {u} (fun y : ↥V → A × Tag.Bits => Tag.mark 0 (y u)) :=
    fun _ _ he => congrArg (Tag.mark 0) (he u (mem_singleton_self _))
  have h₂ : Reads {t} (fun y : ↥V → A × Tag.Bits => Tag.mark 0 (y t)) :=
    fun _ _ he => congrArg (Tag.mark 0) (he t (mem_singleton_self _))
  rw [label_scale,← hP.draw,← Meet.Mixing.Private.integral,mass,Magnet.pair]
  refine congrArg (ζ^2 * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  have he := Law.array_disjoint h₁ h₂ (disjoint_singleton.mpr hne)
    (fun j : ↥V => (reader P).read σ j.val)
  refine he.trans ?_
  refine (congrArg₂ (· * ·) (Magnet.private_sign P Tag.mark u σ)
    (Magnet.private_sign P Tag.mark t σ)).trans ?_
  change _ * (P.read σ (axis D)).mean _ = _
  rw [hP.repeated σ (axis _),Magnet.scaled_axis]
  rfl

def normalized {I : Type} [Fintype I] [MeasurableSpace I]
    (f : Fin 2 → I → ℝ) (v : Letters I) (D : ℕ) (i : Fin 2) (z : I) :=
  f i z * (√(mean v (Lag.pairSites D) (Lag.pairTest f D)))⁻¹

theorem normalized_eq (hP : Exchange.Reads ν ψ e ξ κ γ P v) (hD : 0 < D) (hζ : 0 < ζ)
    (i : Fin 2) :
    normalized mark v D i = fun z => (√(mass ν P D))⁻¹ * Tag.mark i z := by
  funext z
  rw [normalized,measured_pair hP hD,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hζ.le,mul_inv]
  exact (show ζ*Tag.mark i z*(ζ⁻¹*(√(mass ν P D))⁻¹) =
      (ζ*ζ⁻¹)*((√(mass ν P D))⁻¹*Tag.mark i z) by ring).trans
    (by rw [mul_inv_cancel₀ hζ.ne',one_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
