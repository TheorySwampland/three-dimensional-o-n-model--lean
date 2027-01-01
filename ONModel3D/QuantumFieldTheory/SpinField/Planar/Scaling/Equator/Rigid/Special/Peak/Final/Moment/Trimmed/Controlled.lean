module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative comparison uses one exponent for both
partition functions, independent of the screening order. -/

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

def degree (n : ℕ) : ℕ := 32*((53+14*n)+4)
def bill (Z : ℝ) := total Z + 50000
def exponent (n : ℕ) (η α : ℝ) := (((53+14*n:ℕ):ℝ)+4)/min η α

theorem degree_le (n : ℕ) : 74 ≤ degree n := by unfold degree; omega

theorem bill_le (hZ : 0 < Z) : 50000 ≤ bill Z := by
  unfold bill total
  exact le_add_of_nonneg_left (by positivity)

theorem bill_pos (hZ : 0 < Z) : 0 < bill Z := lt_of_lt_of_le (by norm_num) (bill_le hZ)

theorem exponent_pos (n : ℕ) (hy : 0 < e) (ha : 0 < α) :
    0 < exponent n e α := by unfold exponent; positivity

def SeriesOn (h : Scope F Y w M a q p C l H U D E K f g ω) :=
  ∀ R ≥ U, Trial.Envelope F (Trial.schedule Y (zero_le_one.trans h.amp)
    h.pos (C*R^12) (F.mass f)) f g K

theorem controlled (h : Scope F Y w M a q p C l H U D E K f g ω)
    (hs : SeriesOn h) (hn : 65 ≤ (n:ℝ)*(Y.σ/2)) (hZ : 0 < Z) (hα : 0 < α)
    (ht : Tails F w a f ω g 1 i U E α) :
    Controlled (bill Z*U^(degree n)) (exponent n Y.η α) (weighted F w a f ω 1 i g) := by
  have hh := Trial.control h.packet (zero_le_one.trans h.amp) h.pos h.resources
    hn hα h.exchange h.data h.length hs (Or.inl (Weight.one F 1 0)) ht
  dsimp only at hh
  have hu := zero_lt_one.trans_le h.resources.inner.one
  have hd : (U^32)^(((53+14*n:ℕ):ℝ)+4) = U^(degree n) := by
    rw [degree,pow_mul,← rpow_natCast (U^32) (53+14*n+4)]
    push_cast
    rfl
  have hk : 50000*(U^32)^(((53+14*n:ℕ):ℝ)+4) ≤ bill Z*U^(degree n) := by
    rw [hd]
    exact mul_le_mul_of_nonneg_right (bill_le hZ) (pow_nonneg hu.le _)
  intro r hr
  obtain ⟨φ,hφ,hφ'⟩ := hh r hr
  exact ⟨_,hφ.mono (mul_le_mul_of_nonneg_right hk (rpow_nonneg hr.1.le _)),
    fun t ht => (hφ' t ht).trans (mul_le_mul_of_nonneg_right hk hr.1.le)⟩

theorem partition_bound {h : Scope F Y w M a q p C l H U D E K f g ω}
    (hs : SeriesOn h) : Series (4*U) (partition F f g) := by
  have hk : K ≤ U := by simpa only [pow_one] using h.resources.mass.bound
  exact (hs U le_rfl).mass.mono (mul_le_mul_of_nonneg_left hk (by norm_num))

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
