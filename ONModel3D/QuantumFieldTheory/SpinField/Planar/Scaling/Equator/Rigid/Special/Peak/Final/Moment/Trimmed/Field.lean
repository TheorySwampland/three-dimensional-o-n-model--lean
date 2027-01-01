module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screen.Distant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Verify the magnetic ordering and the exterior comparison on
the actual lattice for every nonnegative test. -/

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

open Equator.Quiet.Profile (gain_pos)
open Equator.Quiet.Profile.Insertion (cut_mem)

def loss (Z W : ℝ) (j : ℕ) := 1+Z+(max W (10^8))^j

theorem loss_pos (hZ : 0 < Z) (W : ℝ) (j : ℕ) : 0 < loss Z W j := by
  have hp : 0 < max W (10^8:ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right ..)
  unfold loss
  positivity

theorem extend {r : ℝ} (h : F.Pairing f z r r Z) (hh : Z ≤ H) :
    F.Pairing f z r r H :=
  ⟨h.free,h.smooth,h.compact,h.nonneg,fun hx hy => (h.cov hx hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hx.nonneg) hy.nonneg)⟩

variable (h : Basis F Y w M a q p C l d e A E X K P α β n L ℓ c x ω)
include h

namespace Basis

theorem ordered : UnitPrice.profile F (shrink w ℓ) ω ≤ UnitPrice.profile F w ω := by
  intro y
  unfold UnitPrice.profile Frame.source
  refine mul_le_mul_of_nonneg_right ?_ (gain_pos (exp_pos _)).le
  change cut ℓ y ≤ _
  rcases le_total ‖y‖ w.f with hy|hy
  · rw [cut_one (zero_lt_one.trans_le h.ready.packet.test) hy]
    exact (cut_mem ..).2
  rw [cut_zero h.positive (h.size.trans hy)]
  exact (cut_mem ..).1

theorem coincident (y : Point 2) (hy : ‖y‖ ≤ ℓ/4) :
    UnitPrice.profile F w ω y = UnitPrice.profile F (shrink w ℓ) ω y := by
  have hh : ‖y‖ ≤ ℓ := by linarith only [hy,h.positive]
  simp only [UnitPrice.profile,Frame.source,shrink,cut_one h.positive hh,
    cut_one (zero_lt_one.trans_le h.ready.packet.test) (show ‖y‖ ≤ w.f by
      linarith only [hh,h.size,h.positive])]

theorem floor (y : Point 2) (hy : ‖y‖ ≤ ℓ/4) :
    Chart.floor A ≤ UnitPrice.profile F (shrink w ℓ) ω y := by
  apply Chart.field_floor h.ready.optics.price h.shape h.range.size h.large
    (show ‖y‖ ≤ ℓ by linarith only [hy,h.positive])
  linarith only [norm_sub_le y c,h.left,h.length,h.positive,hy]

theorem screen (hZ : 0 < Z)
    (he : Shelter.Exterior F.ν S ψ O (Chart.floor A) Z W j N)
    (hn : 2*(N:ℝ) ≤ M) (hv : Shelter.Visit F.ν S ψ O F w.f)
    (hg : Test 1 x g) (hp : 0 ≤ g) :
    Screened F w (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) g ℓ (loss Z W j) j := by
  have hl := h.positive
  have hw := h.size
  have hu : ℓ ≤ w.f := by linarith only [hl,hw]
  have hi : 0 < max W (10^8:ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right ..)
  rcases le_total ℓ (max W (10^8)) with hh|hh
  · left
    rw [one_le_div (pow_pos hl _)]
    exact (pow_le_pow_left₀ hl.le hh j).trans (le_add_of_nonneg_left (by positivity))
  have hj := (le_max_left ..).trans hh
  have hr := (le_max_right ..).trans hh
  have ha : Shelter.Visit F.ν S ψ O F ℓ := fun i hi h₀ =>
    hv i hi (h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
      (by norm_num)) (exp_pos _).le))
  have hz : Z/ℓ^j ≤ loss Z W j/ℓ^j :=
    div_le_div_of_nonneg_right (by unfold loss; linarith only [pow_pos hi j]) (pow_pos hl _).le
  right
  intro t ht
  have h₁ := (Chart.perturb h.ready.optics h.shape h.range h.ready.packet.test h.ready.room hg hp).uniform t ht
  have h₂ := (Chart.perturb (w := shrink w ℓ) h.ready.optics h.shape h.range h.large h.ready.room hg hp).uniform t ht
  have h₃ := protected_field h.ready.packet he rfl (UnitPrice.Screen.mesh h.ready hn)
    ha hr hj h₁.toCompactSource h₂.toCompactSource h₂.nonneg
    (fun y hy => (h.floor y hy).trans (le_add_of_nonneg_right (mul_nonneg ht.1 (hp y))))
    (fun y => add_le_add_left (h.ordered y) _) (fun y hy => by
      simp only [affine,Pi.add_apply]
      exact congrArg (· + (t • g) y) (h.coincident y hy))
  refine ⟨hr,h₃.common,?_⟩
  intro z hd
  obtain ⟨hx,hy⟩ := h₃.split z hd
  refine ⟨fun hx' => ⟨extend (hx hx').1 hz,extend (hx hx').2 hz⟩,?_⟩
  intro hy' X Y U h₀ h₄ h₅
  exact (hy hy' X Y U h₀ h₄ h₅).trans (mul_le_mul_of_nonneg_right hz (sq_nonneg _))

end Basis
end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
