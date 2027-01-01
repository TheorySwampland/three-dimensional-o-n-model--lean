module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Interface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assemble one physical panel from a rate-independent budget and an aperture-dependent series cutoff. The interpolation order only enters the latter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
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

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}


namespace Model

variable {Z : Model F.ν B L} {w : Window} {N : ℝ}

theorem panel (h : Z.Mesh F w.v w.u) (hs : Source.Cloud.Slice F L a q t w.v)
    (hq : 0 ≤ q) (ht : q ≤ Z.base.σ/2) (he : w.v^(-q) ≤ exp (γ*M))
    (hm : 0 ≤ γ*M) (hf : 0 < w.f) (hc : Counted F M a γ) (hK : 1 ≤ K)
    (hb : Budget (tune Z.base K (γ*M)) Z.C Z.J Z.K
      (exp (γ*M)) (exp (4*(γ*M))) (exp (3*(γ*M))) (exp (R*(γ*M))))
    (ha : Allow B (exp (R*(γ*M))) (K*exp (K*(γ*M))) (exp (γ*M)) (K*exp (K*(γ*M))) A)
    (h₁ : 2*(rough Z.C F.ρ+Z.K) ≤ N)
    (h₂ : roughRead Z.base Z.K (exp (4*(γ*M))) w.u (rough Z.C F.ρ) ≤ N)
    (h₃ : Transfer 1 N (exp (3*(γ*M))))
    (h₄ : |Frame.countUnit Z.base.T Z.base.C (exp (2*(γ*M))) γ 1| * exp (γ*M) ≤
      exp (4*(γ*M))) (h₅ : 0 < γ) (h₆ : q ≤ γ) (h₇ : w.u^(-γ) ≤ exp (γ*M)) :
    Panel F w (tune Z.base K (γ*M)) Z.n Z.m Z.k a q t Z.C Z.J (exp (γ*M))
      Z.K (exp (4*(γ*M))) N (exp (3*(γ*M))) (exp (R*(γ*M)))
      (M/2) (K*exp (K*(γ*M))) A := by
  have st := h.station K (γ*M) hs hq ht he
  have hp := hs.size
  refine ⟨⟨st,h.ratio,Z.positive.le,h₃,(exp_pos _).le,hb.unit,h₁,h₂,hb.sensor,
    hb.pair,hb.left,hb.joint,hb.expense⟩,ha,one_le_exp hm,hf,by positivity,?_,?_,?_⟩
  · change K*exp (K*(γ*M)) ≤ 1 + |K| *exp (K*(γ*M))-1
    rw [abs_of_nonneg (zero_le_one.trans hK)]
    linarith only
  · intro ω hω
    have hi : |F.correction 1 0 ω / a| ≤ (tune Z.base K (γ*M)).D := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,Frame.correction,Frame.position_zero]
      exact (hc _ hω).1
    refine ⟨hi,(st.count h₅ h₆ h₇ hi).trans ?_⟩
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₄ hp.le
  intro r hr
  apply (hc r hr).2.trans
  exact mul_le_mul_of_nonneg_right
    ((exp_le_exp.mpr (le_mul_of_one_le_left hm hK)).trans
      (le_mul_of_one_le_left (exp_pos _).le hK)) hp.le

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
