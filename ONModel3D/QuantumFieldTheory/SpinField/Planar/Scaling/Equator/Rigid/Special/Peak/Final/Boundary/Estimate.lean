module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Edges
import Mathlib.Tactic.Positivity

/-! The differentiated special motion controls the central
test uniformly over the active spherical annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

variable {m G ε : ℝ}

def residual (B E R G J ε : ℝ) :=
  3*E^2*ε + shellCost B E (250*E^2) * R^(-(1/4:ℝ)) * (G*J)

theorem Active.estimate (g : Active p (exp m) h x) (hb : Optics.Constants F.ν B)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hr : Room w B (exp m) D₀ E₀ M) (hw : Shell w (exp m))
    (hk : 1 ≤ K) (hc : Controlled K) (hj : cost K (exp m) h ≤ D₀)
    (he : 0 ≤ ε) (hG : 0 ≤ G)
    (hv : Variation.Estimate F w (B^2) D₀ E₀ M ε)
    (hg : Separated F w p.s m G) :
    ∃ e, HasDerivAt (Carry.test F w p.t p.s h x)
      (rawMoment F w p.t p.s h x p.u + e) p.u ∧
      |e| ≤ residual B (exp m) w.f G (cost K (exp m) h) ε := by
  have hz (y : Point 2) (hy : Carry.rim F w p.t p.s x p.u y ≠ 0) :=
    g.edge_zero (y := y) hw (left_ne_zero_of_mul hy)
  have ht (y : Point 2) : Carry.rim F w p.t p.s x p.u y * cut w.u y = 0 := by
    by_cases hy : Carry.rim F w p.t p.s x p.u y = 0
    · rw [hy,zero_mul]
    rw [(hz y hy).1,mul_zero]
  obtain ⟨e,hd,hl⟩ := Carry.test_derivative hb.free hρ hA hw.pos p.pos g.width.1
    g.pole hv (g.ward hb hr hk hc hj) ht
    (fun y hy => g.distant hg (hz y hy).2.1 hk hc)
    (fun _ hy => (g.edge_zero hw hy).2.2)
  refine ⟨e,hd,hl.trans (add_le_add (mul_le_mul_of_nonneg_right g.total he)
    (mul_le_mul_of_nonneg_right (g.rim_price hb hw) ?_))⟩
  exact mul_nonneg hG (zero_le_one.trans (g.cost_ge hk))

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
