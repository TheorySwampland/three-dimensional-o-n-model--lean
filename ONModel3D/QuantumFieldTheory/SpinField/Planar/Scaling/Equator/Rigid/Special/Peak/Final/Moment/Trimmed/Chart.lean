module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The true source and its radial cutoff coincide in a collar.
Inside the collar the common positive lower bound is independent
of the lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

open UnitPrice (Ready high)
variable {X A d β η P T V N₀ : ℝ} {b' : Point 2 → ℝ}

structure Basis (F : Frame) (Y : Shell F.ν B G) (w : Window)
    (M a q p C l d e A E X K P α β : ℝ) (n : ℕ)
    (L ℓ : ℝ) (c x : Point 2) (ω : Point 2 → ℝ) : Prop where
  ready : Ready F Y w M a q p C l d e A E X K P α β n
  range : Range 1 1 L c x d
  shape : Shape 1 1 L c ω
  radius : 1000 ≤ ℓ
  square : ℓ^2 ≤ 4*L
  left : ‖c‖ ≤ ℓ/1000
  right : ‖x‖ ≤ ℓ/1000

variable (h : Basis F Y w M a q p C l d e A E X K P α β n L ℓ c x ω)
include h

namespace Basis

theorem large : 1 ≤ ℓ := by linarith only [h.radius]

theorem positive : 0 < ℓ := one_pos.trans_le h.large

theorem length : ℓ ≤ L := by
  have hh := mul_le_mul_of_nonneg_right h.radius h.positive.le
  linarith only [hh,h.square,h.positive]

theorem size : 4*ℓ ≤ w.f := by
  have hd := h.ready.epoch
  have he := h.ready.widths.field
  have hl := (log_le_iff_le_exp (zero_lt_one.trans_le h.range.size)).mp h.range.wide
  have hh : 4 ≤ exp (49*d) := by linarith only [add_one_le_exp (49*d),hd]
  have hi := mul_le_mul hh (h.length.trans hl) h.positive.le (exp_pos _).le
  rw [← exp_add,show 49*d+d = 50*d by ring] at hi
  exact hi.trans he

theorem outer : ℓ ≤ w.L := (by linarith only [h.size,h.positive] : ℓ ≤ w.f).trans
  h.ready.packet.edge

theorem center : depth c ≤ L := by
  unfold depth
  linarith only [h.length,h.radius,h.left]

theorem target : depth x ≤ L := by
  unfold depth
  linarith only [h.length,h.radius,h.right]

theorem drive (hb : Test 1 x b') :
    Source.Insertion.driveTest F (UnitPrice.profile F w ω) ω b' =
      Source.Insertion.driveTest F (UnitPrice.profile F (shrink w ℓ) ω) ω b' := by
  funext y
  by_cases hy : b' y = 0
  · simp only [Source.Insertion.driveTest,Pi.mul_apply,hy,mul_zero]
  have hi := Chart.near_support hb hy
  rw [dist_comm,dist_eq_norm] at hi
  have ht : ‖y‖ ≤ ℓ := by linarith only [norm_sub_norm_le y x,h.right,h.radius,hi]
  simp only [Source.Insertion.driveTest,Pi.mul_apply,Source.Insertion.drive,UnitPrice.profile,
    Frame.source,shrink,cut_one h.positive ht,
    cut_one (zero_lt_one.trans_le h.ready.packet.test) (show ‖y‖ ≤ w.f by
      linarith only [h.size,h.positive,ht])]

end Basis
end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
