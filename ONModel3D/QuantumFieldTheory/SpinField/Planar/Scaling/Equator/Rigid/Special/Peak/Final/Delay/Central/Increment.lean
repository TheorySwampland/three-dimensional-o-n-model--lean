module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the actual short-distance exponent when the intermediate aperture
does not fit between the two marks. -/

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

theorem lineCost_large (hK : 1 ≤ K) (hA : 1 ≤ A) : 2*K^3 ≤ lineCost K A := by
  have hp := zero_lt_one.trans_le hK
  unfold lineCost
  have ht := pow_le_pow_right₀ hK (by norm_num : 3 ≤ (5:ℕ))
  exact le_trans (by linarith only [ht,show 0 ≤ K^5 by positivity] : 2*K^3 ≤ 16*K^5)
    (le_mul_of_one_le_right (by positivity) (by linarith only [hA]))

theorem Pair.increment (h : Pair F w G a q t b d x) (hk : Tariff G K)
    (hn : Degree G.V.σ N) (hs : σ ∈ Ioc (0:ℝ) 1) (hw : w.u ≤ σ^N)
    (hρ : F.ρ ≤ (σ^N)^3) (hl : Line F G f g) (ha : Modulus (8*N) A)
    (hA : 1 ≤ A) (hv : v ∈ Icc (0:ℝ) (1/4)) :
    |reading F w a x (affine f g v) - reading F w a x f| ≤
      lineCost K A * (σ + σ^(-(1/64:ℝ))*v) * b^(-(4:ℝ)) := by
  rcases le_total (σ^8) b with he|he
  · have hu : σ^N ≤ b := le_trans (b := σ^8) (by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by exact_mod_cast hn.large)) he
    have hh : Aperture F w G a q t b d x (σ^N) := ⟨h,⟨hw,hu⟩,hρ⟩
    exact hh.line hk hn hs he hl ha hA hv
  have h₁ := hl.inner v (by rw [abs_of_nonneg hv.1]; linarith only [hv.2])
  have hp := h.pos
  have hK := hk.pos
  have hσ := hs.1
  have hv' := hv.1
  have hL := lineCost_large hk.unit hA
  refine (abs_sub ..).trans ((add_le_add (h.bound hk h₁) (h.bound hk hl.base)).trans ?_)
  rw [← two_mul,← mul_assoc,mul_assoc (lineCost K A)]
  exact mul_le_mul hL ((spare hs hp he).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
    (by positivity) ((show 0 ≤ 2*K^3 by positivity).trans hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
