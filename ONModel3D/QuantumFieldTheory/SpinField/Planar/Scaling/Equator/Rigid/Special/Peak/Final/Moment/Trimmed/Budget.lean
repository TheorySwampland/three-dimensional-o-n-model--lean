module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enlarge to one polynomial radius which covers both tails.
The large cutoff does not appear in this polynomial. -/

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

def index (P T : ℝ) := 3*max P T

def budget (K R P T L : ℝ) := (K+R+4)*L^(index P T)

theorem index_large (hp : 1 ≤ P) (T : ℝ) : 1 ≤ index P T := by
  unfold index
  linarith only [hp,le_max_left P T]

theorem covers (hK : 1 ≤ K) (hR : 1 ≤ R) (hP : 1 ≤ P) (hL : 1 ≤ L) (T : ℝ) :
    K ≤ budget K R P T L ∧ R ≤ budget K R P T L ∧ 4*L ≤ budget K R P T L := by
  have hh : L ≤ L^(index P T) :=
    (rpow_one L).symm.trans_le (rpow_le_rpow_of_exponent_le hL (index_large hP _))
  unfold budget
  have hx := le_mul_of_one_le_right (by linarith only [hK,hR] : 0 ≤ K+R+4)
    (hL.trans hh)
  exact ⟨(by linarith only [hx,hK,hR]),(by linarith only [hx,hK,hR]),
    mul_le_mul (by linarith only [hK,hR]) hh (zero_le_one.trans hL) (by linarith only [hK,hR])⟩

theorem high_le (hK : 1 ≤ K) (hp : 1 ≤ P) (hL : 1 ≤ L) (hc : depth c ≤ L)
    (hx : depth x ≤ L) (hR : K ≤ R) (hT : 3*P ≤ T) :
    high K P 1 L c x ≤ R*L^T := by
  have h₁ := zero_lt_one.trans_le hK
  have h₂ := zero_lt_one.trans_le hL
  have h₃ := depth_pos c
  have h₄ := depth_pos x
  have hv : UnitPrice.radius 1 L c x ≤ L^3 := by
    rw [UnitPrice.radius,inv_one,one_mul,pow_succ,sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hx h₂.le) hc h₃.le (by positivity)
  refine mul_le_mul hR ?_ (rpow_nonneg (by unfold UnitPrice.radius; positivity) _)
    (h₁.le.trans hR)
  refine (rpow_le_rpow (by unfold UnitPrice.radius; positivity) hv
    (zero_le_one.trans hp)).trans ?_
  rw [← rpow_natCast L 3,← rpow_mul h₂.le]
  exact rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hT)

theorem both (hK : 1 ≤ K) (hR : 1 ≤ R) (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hL : 1 ≤ L) (hc : depth c ≤ L) (hx : depth x ≤ L) :
    high K P 1 L c x ≤ budget K R P T L ∧ high R T 1 L c x ≤ budget K R P T L := by
  unfold budget index
  exact ⟨high_le hK hP hL hc hx (by linarith only [hR])
    (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)),
    high_le hR hT hL hc hx (by linarith only [hK])
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))⟩

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
