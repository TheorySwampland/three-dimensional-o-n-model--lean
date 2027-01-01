module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Leg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the external magnetic factor at the observed point. Its length
is bounded by twice the optical increment across the observation region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

open Source.Expansion (Leg Posted measured Segment)
variable {h₀ : ℝ}

open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
variable {W y : ℝ} {p₀ : Point 2}
variable {β : ℝ}

open Source.Insertion (drive)

theorem absolute (hk : Tariff G K) (hf : Local G f) (ω : Point 2 → ℝ) (x : Point 2) :
    |drive F f ω x| ≤ K^2 := by
  rw [drive,abs_mul,abs_neg,abs_of_nonneg (hf.source.range x).1,sq]
  exact mul_le_mul ((G.codim _).trans hk.slope) ((hf.source.range _).2.trans hk.source)
    (hf.source.range _).1 hk.pos.le

theorem difference_source (hk : Tariff G K) (hv : v ∈ Icc (0:ℝ) 1) (hs : 0 ≤ σ)
    (w : Window) (x : Point 2) :
    |Single.field F w v σ 0 x - Single.field F w 0 0 0 x| ≤ K^2*Single.length v σ 0 x := by
  have hi := (length_bound hv hs x).1
  have hl := gain_change G le_rfl hi F.t
  rw [sub_zero,show gain F.ν F.t (exp 0) = 1 by simp [gain,(amp_pos F.ν F.t).ne']] at hl
  rw [field_eq,field_eq,flat,profile,Pi.mul_apply,← mul_sub_one,abs_mul,
    abs_of_nonneg (cut_mem _ _).1,sq]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_mem _ _).2).trans (hl.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hk.slope hk.source G.V.field hk.pos.le) hi))

theorem Trial.drive_change (h : Trial F w G a q t b d x σ L N K)
    (hv : v ∈ Icc (0:ℝ) 1) (ht : v ≤ σ*L^2) (hs : σ*L^2 ≤ 1/2) :
    |drive F (Single.field F w v σ 0) (Single.length v σ 0) x -
      drive F (Single.field F w 0 0 0) (Single.length 0 0 0) x| ≤ 4*K^3*decay σ L := by
  have hk := h.cost
  have hp := hk.pos
  have hu := h.strip.curvature.1
  let y := Single.length v σ 0 x
  have he := length_bound hv hu.le x
  have hy : y ≤ 2*(σ*L^2) := by
    unfold y
    linarith only [he.2,ht,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h.pointBound 2) hu.le]
  have hy' : 0 ≤ y := he.1
  have hh := h.toReady.shift y ⟨hy',by linarith only [hs,hy]⟩
  have hd : |codim F.ν (F.t+y) - codim F.ν F.t| ≤ K^2*y := by
    rw [sq]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hk.shift h.sizeBound h.chain.size.le hp.le) hy')
  have h₁ := difference_source hk hv hu.le w x
  let f₀ := Single.field F w 0 0 0
  let f₁ := Single.field F w v σ 0
  have h₂ : |f₀ x| ≤ K := by
    rw [show f₀ = _ from field_eq F w 0 0,flat,abs_of_nonneg (cut_mem _ _).1]
    exact (cut_mem _ _).2.trans hk.unit
  have ho : Single.length 0 0 0 x = 0 := by simp [Single.length,D,Q]
  rw [drive,drive,ho,add_zero]
  change |-codim F.ν (F.t+y)*f₁ x - -codim F.ν F.t*f₀ x| ≤ _
  rw [show -codim F.ν (F.t+y)*f₁ x - -codim F.ν F.t*f₀ x =
    (codim F.ν F.t-codim F.ν (F.t+y))*f₀ x -
      codim F.ν (F.t+y)*(f₁ x-f₀ x) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm (codim F.ν F.t)]
  refine (add_le_add (mul_le_mul hd h₂ (abs_nonneg _) (by positivity))
    (mul_le_mul ((G.codim _).trans hk.slope) h₁ (abs_nonneg _) hp.le)).trans ?_
  change K^2*y*K + K*(K^2*y) ≤ _
  exact le_trans (le_of_eq (by ring : K^2*y*K + K*(K^2*y) = 2*K^3*y))
    ((mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left h.strip.height two_pos.le))
      (by positivity : 0 ≤ 2*K^3)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
