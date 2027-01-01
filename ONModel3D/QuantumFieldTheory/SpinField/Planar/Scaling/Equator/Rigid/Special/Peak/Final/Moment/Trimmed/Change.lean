module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exterior price acts on the center of the finite response
integral. The two tails retain their separate powers. -/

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

def charge (R U Z ℓ η α : ℝ) (j : ℕ) :=
  27*9^3*R^4*(3*allowance R Z ℓ j)+2*(U^26*R^(-η))+2*(2*U*R^(-α))

variable (h : Pair F Y w M a q p C l H U D E K ℓ Z j f f' g ω)
include h

theorem centered (hr : U ≤ R) (ht : t ∈ Icc (0:ℝ) (1/2))
    (hs : Tails F w a f ω g 1 i U E α) :
    |change F w a f ω 1 i g t-change F (shrink w ℓ) a f' ω 1 i g t| ≤
      charge R U Z ℓ Y.η α j := by
  have hh : t/2 ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
  have hR := (unit h).trans hr
  have hp := zero_lt_one.trans_le hR
  have hl := length_pos h
  have hZ := h.positive
  have he := one_le_exp (h.long.packet.depth.trans h.long.packet.time)
  rw [change,change,identity,identity]
  refine cancel_three hl h.upper (one_le_mul_of_one_le_of_one_le hR he) hR
    (show 0 ≤ allowance R Z ℓ j by unfold allowance; positivity) ?_ ?_ ?_
    (inner h.long hr hh i) (inner h.short hr hh i)
    (late h.long hr hh hs) (late h.short hr hh (tails h α 1 i))
  · intro z hz hs
    exact left_far (h.long.active hr hz) hh hz.2.1.le hl hs hZ h.support
  · intro z hz hs
    exact right_far (h.short.active hr hz) hh hz.2.1.le hl hs hZ h.support
  intro z hz hs
  exact near (h.long.active hr hz) (twin h hr hz hs) hh hz.2.1.le hl h.support hZ

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
