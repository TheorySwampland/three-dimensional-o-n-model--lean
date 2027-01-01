module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Band.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix the interpolation constants before the sample and the time are selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}
open Source.Strong (Placement)
open Source.Cloud (leg)
open StatisticalMechanics
variable {τ : ℝ}
variable {n₀ n₁ : ℕ} {X₁ : ℝ}

def Scheduled (s : Schedule ν (budget B)) (K C R₀ : ℝ) (n₀ : ℕ) (U : ℝ) :=
  ∀ {F : Frame} {w : Window} {n m k : ℕ} {a q τ C₁ C₂ E b X₁ t : ℝ}
    (e : F.ν = ν) (_h : Optics.Constants F.ν B),
    Station F (e.symm ▸ s) n m k a q τ w.v w.u C₁ C₂ E →
    F.ρ = w.v^2 → |F.correction 1 0 (fun _ => t)/a| ≤ s.D →
    Single.Pressure.Ratio F (budget B) K → Covers F t b C R₀ X₁ →
    24*exp X₁ ≤ w.f → 0 ≤ X₁ → (n₀:ℝ)*log 2 ≤ X₁ →
    t ∈ Icc (0:ℝ) 1 → Seam.Priced (U*a) X₁ (Seam.P F w t)


theorem scheduled {s : Schedule ν (budget B)} {R₀ : ℝ}
    (hb : 1 ≤ B) (hh : 2 ≤ s.H) (hh' : B*B^2 ≤ s.H)
    (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, ∃ U ≥ (1:ℝ), Scheduled s K C R₀ n₀ U := by
  obtain ⟨η,J,ha⟩ := limit hb
  obtain ⟨A,D,ho⟩ := order s K
  obtain ⟨L,hL,hg⟩ := grow s
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max R₀ (4*J*6^8)) one_lt_two
  let V := max (max 1 (L*(B*B^2))) (bandCost s K C J D)
  have hv : 1 ≤ V := (le_max_left ..).trans (le_max_left ..)
  obtain ⟨P,hP,hi⟩ := Pole.interpolate (zero_lt_one.trans_le hv) (n+1)
  have hr : Integrated V P (n+1) := hi
  let U := exp 3*max P V
  refine ⟨n+1,U,one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num))
    (hv.trans (le_max_right ..)),?_⟩
  intro F w n₁ m k a q τ C₁ C₂ E b X₁ t e h hp hρ hc hk hs hw hx hl ht
  subst ν
  change Station F s n₁ m k a q τ w.v w.u C₁ C₂ E at hp
  have h₁ : 1 ≤ w.f := by linarith only [hw,one_le_exp hx]
  refine priced hp.slice.size ht (zero_le_one.trans (hv.trans (le_max_right ..)))
    (hr.price hx hl (fun σ hσ => ?_) (fun j hj hj' => ?_))
  · exact (price_all h hp hg hc h₁ ht.1 hσ.le).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..))
        (zero_le_one.trans (le_max_left ..)))
  have hr' := hn.le.trans (pow_le_pow_right₀ one_le_two (show n ≤ j by omega))
  obtain ⟨c,d,hb⟩ := band h ha ht hp hρ hc hh hh' hk hK ho hs hC hw
    (show 1 ≤ j by omega) ((le_max_right ..).trans hr') ⟨(le_max_left ..).trans hr',hj'⟩
  exact ⟨c,d,fun σ hσ => (hb _ hσ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) (by positivity)) (sq_nonneg _))⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
