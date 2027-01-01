module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A difference of the two derivatives is linear under all
localizations of the test. Apply the common estimate before taking
the signed difference. -/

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

def linear (F : Frame) (w v : Window) (a : ℝ) (f f' ω : Point 2 → ℝ) (i : Fin 3)
    (g : Point 2 → ℝ) :=
  derivative F w a f ω 1 i g - derivative F v a f' ω 1 i g

theorem local_linear (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hf' : CompactSource f') :
    Test.Linear (linear F w v a f f' ω i) x := by
  intro h hh p
  have hv := derivative_linear (w := w) (a := a) (ω := ω) (J := 1) (i := i)
    (d := 1) hρ hA hf h hh p
  have hw := derivative_linear (w := v) (a := a) (ω := ω) (J := 1) (i := i)
    (d := 1) hρ hA hf' h hh p
  simp only [one_smul] at hv hw
  unfold linear
  rw [hv,hw]
  ring

def Signed (K : ℝ) :=
  ∀ {F : Frame} {w v : Window} {a C t : ℝ} {i : Fin 3} {f f' ω g : Point 2 → ℝ} {x : Point 2},
    0 < F.ρ → IsBoundedObservable F.A → CompactSource f → CompactSource f' →
    0 ≤ t → 0 ≤ C → Test.Checks (linear F w v a f f' ω i) x C →
    Test 1 x g → |linear F w v a f f' ω i (t • g)| ≤ K*t*C

theorem signed : ∃ K ≥ (1:ℝ), Signed K := by
  obtain ⟨K,hK,h⟩ := Test.localize
  refine ⟨2*K,by linarith only [hK],?_⟩
  intro F w v a C t i f f' ω g x hρ hA hf hf' ht hC hc hg
  obtain ⟨j,k,hj,hj',hk,hk',rfl⟩ := hg.split
  have he := h x _ C (local_linear hρ hA hf hf') hc hC
  have hm := (abs_sub ..).trans (add_le_add (he _ hj hj') (he _ hk hk'))
  unfold linear at hm ⊢
  rw [derivative_sub hρ hA hf hj.compact hk.compact,
    derivative_sub hρ hA hf' hj.compact hk.compact,← mul_sub,
    sub_sub_sub_comm,abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left hm ht).trans_eq (by ring)

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
