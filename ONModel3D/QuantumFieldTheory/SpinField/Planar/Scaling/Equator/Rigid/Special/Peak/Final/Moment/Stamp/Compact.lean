module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a compact set of units the magnetic and physical rescalings
cost a single constant, common to the two cutoff comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

variable {U V X Z : ℝ}

def factor (D : ℝ) := (D+D)*D^2

theorem factor_pos (hd : 0 < D) : 0 < factor D := by unfold factor; positivity

theorem compact (hp : 0 < P) (hp' : 4*P ≤ 1) (hK : 1 ≤ K) (hb : 0 < B)
    (hB : B ∈ Icc D⁻¹ D) (hZ : 0 ≤ Z)
    (h : |B^2*U| ≤ K*(Unit.total a B P)^2*Z) :
    |U| ≤ K*a^2*factor D*Z := by
  have hh := hb.trans_le hB.2
  have hi := (inv_le_comm₀ hb hh).mpr hB.1
  have ht := stretch hb hp hp'
  rw [rpow_one,rpow_neg hb.le,rpow_one] at ht
  have hs := ht.trans (add_le_add hB.2 hi)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),Unit.total,mul_pow] at h
  have hc := zero_lt_one.trans_le hK
  have hu := (le_mul_of_one_le_right (abs_nonneg U)
    (one_le_pow₀ ((inv_le_iff_one_le_mul₀ hb).mp hi) (n := 2)))
  rw [mul_comm D B,mul_pow,← mul_assoc,mul_comm |U|] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_right (h.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) hc.le) hZ)) (sq_nonneg _)).trans_eq ?_)
  unfold factor
  ring

theorem error_sub {a b c d h k : ℝ}
    (ha : |c-a| ≤ h) (hb : |d-b| ≤ h) (hc : |c-d| ≤ k) :
    |a-b| ≤ k+2*h := by
  have he := (abs_sub_le a c b).trans (add_le_add le_rfl (abs_sub_le c d b))
  rw [abs_sub_comm a c] at he
  linarith only [ha,hb,hc,he]

theorem error_add {a b h k : ℝ}
    (ha : |b-a| ≤ h) (hb : |b| ≤ k) : |a| ≤ k+h := by
  have he := abs_sub_le a b 0
  rw [sub_zero,sub_zero,abs_sub_comm a b] at he
  linarith only [ha,hb,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
