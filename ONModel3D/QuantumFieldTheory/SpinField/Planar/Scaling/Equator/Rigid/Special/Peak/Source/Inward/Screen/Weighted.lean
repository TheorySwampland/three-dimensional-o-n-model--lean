module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted field difference has a common power of the visit
budget, even when the order of decay increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)
open Moment.Trial (Envelope Tails schedule)
open Guard (Scope)

variable {F : Frame} {w : Window} {f g ω b : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v B C M q p l H U D E K R η : ℝ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {n : ℕ}

open Source.Expansion (Series)
open Moment.Interpolate (Controlled)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {O : Set (FieldLaw 2)} {m k N j : ℕ} {W b₀ Z α A : ℝ} {z : Site}

def bill (Z : ℝ) := 50000+8*(27*9^3*Z+3)

theorem bill_large (hZ : 0 < Z) : 50000 ≤ bill Z :=
  le_add_of_nonneg_right (by positivity)

theorem bill_pos (hZ : 0 < Z) : 0 < bill Z := by unfold bill; positivity

variable (h : WindowData F Y w M a q p C l H U D E K f g ω W Z (order k m) x c J)
    (hZ : 0 < Z)
include h hZ

theorem field (n : ℕ) (hα : 0 < α)
    (hk : (2*m:ℕ) ≤ (k:ℝ)*Y.η) (ha : (2*m:ℕ) ≤ (k:ℝ)*α)
    (hl : Tails F w a f ω g J i U E α) (hs : Series (4*K) (partition F f g))
    (ht : t ∈ Icc (0:ℝ) (1/2)) :
    |weighted F w a f ω J i g t| ≤ bill Z*U^(power n)*(W^(2*m))⁻¹ := by
  have hu := h.scope.resources.inner.one
  have hf := zero_lt_one.trans_le hu
  have hw := one h
  have hp := zero_lt_one.trans_le hw
  have hr := le_mul_of_one_le_right hf.le (one_le_pow₀ hw (n := k))
  have hb := (variation h hZ ht hl hr).trans (amount hu hw Y.small.1 hα hk ha)
  have he : K ≤ U := by simpa only [pow_one] using h.scope.resources.mass.bound
  have hm : |partition F f g t| ≤ 8*U :=
    (series_bound hs ht).trans (by linarith only [he])
  rw [weighted,abs_mul]
  refine (mul_le_mul hb hm (abs_nonneg _) ((abs_nonneg _).trans hb)).trans ?_
  have hd : 8*(27*9^3*Z+3) ≤ bill Z := le_add_of_nonneg_left (by norm_num)
  have hn := pow_le_pow_right₀ hu (le_trans (by decide : 73 ≤ 74) (high n))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul hd hn (by positivity) (bill_pos hZ).le) (by positivity))

theorem controlled (hα : 0 < α) (hn : 65 ≤ (n:ℝ)*(Y.σ/2))
    (he : ∀ R ≥ U, Envelope F (schedule Y (zero_le_one.trans h.scope.amp)
      h.scope.pos (C*R^12) (F.mass f)) f g K)
    (hl : Tails F w a f ω g J i U E α) :
    Controlled (bill Z*U^(power n)) (((degree n:ℝ)+4)/min Y.η α) (weighted F w a f ω J i g) := by
  have hu := zero_lt_one.trans_le h.scope.resources.inner.one
  have hh := Trial.control h.scope.packet (zero_le_one.trans h.scope.amp) h.scope.pos
    h.scope.resources hn hα h.scope.exchange h.scope.data h.scope.length he h.weight hl
  dsimp only at hh
  have hd : (U^32)^((degree n:ℝ)+4) = U^(power n) := by
    rw [power,pow_mul,← rpow_natCast (U^32) (degree n+4)]
    push_cast; rfl
  have hk : 50000*(U^32)^((degree n:ℝ)+4) ≤ bill Z*U^(power n) := by
    rw [hd]
    exact mul_le_mul_of_nonneg_right (bill_large hZ) (pow_nonneg hu.le _)
  intro r hr
  obtain ⟨φ,hφ,hφ'⟩ := hh r hr
  exact ⟨_,hφ.mono (mul_le_mul_of_nonneg_right hk (rpow_nonneg hr.1.le _)),
    fun t ht => (hφ' t ht).trans (mul_le_mul_of_nonneg_right hk hr.1.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen
end
