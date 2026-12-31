module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Aim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Result
import Mathlib.Tactic.Linarith

/-! Alignment of one cap or a pair, with the centre parameters fixed
at a latitude independently of the radius of the cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set
open Loop (patch)
open Loop.Ratio (radius)
open Latitude (belt widths)
open Transverse (Circles)
open Congruence (Aim)

variable {θ d φ : ℝ} {z : ℝ × ℝ} {t : ℝ × ℝ → ℝ}

theorem cap_circles (hz : z ∈ patch) (hd : d ∈ insert z.1 (Icc 0 (1/100))) (φ : ℝ) :
    Circles (frontier (cap z d φ)) := by
  have hp : (Aim.mark d φ).Safe := Aim.mark_safe hz.1 hd
  rw [← Aim.mark_cut z.1 z.2,Aim.cut_eq hp hz.1 hz.2]
  exact Circles.ball _ (mul_pos (Aim.factor_pos hp hz.1 hz.2) (Latitude.widths_sin hz.2))

theorem polar_circles (hz : z ∈ patch) (hd : d ∈ Icc (-(1:ℝ)/100) (1/100)) :
    Circles (frontier (polar z (z.2+d))) := by
  have hr : z.2 ∈ widths := hz.2
  have hi : z.2+d ∈ Ioo 0 π :=
    ⟨by linarith only [hr.1,hd.1],by linarith only [hr.2,hd.2,pi_gt_three]⟩
  rw [Cap.Polar.eq hz hi]
  exact Circles.ball _ (div_pos (Corner.Shape.radius_pos hi) (orbit_pos hz))

def Seen (t : ℝ × ℝ → ℝ) (E : ℝ × ℝ → Set ℂ) :=
  ∀ z ∈ patch, Cap.Select.Aligned (radius z) (t z) (E z)

def Allowed (d : ℝ → ℝ) := ∀ θ ∈ belt, d θ ∈ insert θ (Icc 0 (1/100))

theorem Requires.seen {E : ℝ × ℝ → Set ℂ} (he : ∀ z ∈ patch, Circles (frontier (E z))) :
    Requires (fun t => Seen t E) :=
  (Requires.listed E).mono fun _ h z hz => h z hz (he z hz)

theorem Requires.cap {d : ℝ → ℝ} (hd : Allowed d) (φ : ℝ) :
    Requires (fun t => Seen t (fun z => Bow.cap z (d z.1) φ)) :=
  Requires.seen fun _ hz => cap_circles hz (hd _ hz.1) φ

theorem Requires.pair {d : ℝ → ℝ} (hd : Allowed d) (φ ψ : ℝ) :
    Requires (fun t => Seen t (fun z => Bow.join z (d z.1) φ ψ)) :=
  Requires.seen fun _ hz => (cap_circles hz (hd _ hz.1) φ).frontier_union
    (cap_circles hz (hd _ hz.1) ψ)

theorem Requires.polar {d : ℝ → ℝ} (hd : ∀ θ ∈ belt, d θ ∈ Icc (-(1:ℝ)/100) (1/100)) :
    Requires (fun t => Seen t (fun z => Bow.polar z (z.2 + d z.1))) :=
  Requires.seen fun _ hz => polar_circles hz (hd _ hz.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
