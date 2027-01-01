module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Marks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Scale.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the pointwise remote bounds to the local dose hypotheses
of the compensated scalar estimate, with one common amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

theorem near_mark (hz : ‖F.position z‖ = k) (hk : 0 < k) (hr : r ≤ k)
    (hy : dist y (F.position z) ≤ r/10^5) : k/2 ≤ ‖y‖ := by
  have hi := norm_le_norm_sub_add (F.position z) y
  rw [← dist_eq_norm,dist_comm,hz] at hi
  linarith only [hi,hk,hr,hy]

theorem dose (h : Optics.Constants F.ν K) (e : Shape 1 ρ L c ω)
    (hr : Range 1 ρ L c x m) (hw : 1 ≤ w.f) (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : 4*depth c ≤ k) (he : expense K L ≤ k^δ) (hk : Scale.Range δ k)
    (hs : 1 ≤ r) (hu : r ≤ k) (hz : ‖F.position z‖ = k)
    (hg : ∀ y, dist y (F.position z) ≤ r/10^5 → light g y) (hσ : σ ≤ 1/8) :
    Fee.Dose F (F.source (cut w.f) ω + t • g) z r (Scale.thin δ k) σ := by
  have ha (y) (hy : dist y (F.position z) ≤ r/10^5) :=
    charge h e hr hw hn ht hc (near_mark hz hk.pos hu hy) (hg y hy) he
  exact ⟨hk.decay,hk.volume hs hu,fun y hy => (ha y hy).1,
    (ha (F.position z) (by rw [dist_self]; linarith only [hs])).oscillation hk.decay.1.le hσ⟩

theorem regular (h : Optics.Constants F.ν K) (e : Shape 1 ρ L c ω)
    (hr : Range 1 ρ L c x m) (hw : 1 ≤ w.f) (hg : Wide L c x g)
    (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1) (hb : 34*b ≤ 1) (hσ : σ ≤ 1/8) (y : Point 2) :
    Source.Cloud.Regular (F.source (cut w.f) ω + t • g) y σ (price K + 1) b :=
  fun _ hv => (uniform h e hr hw hg hn ht y).oscillation
    (add_nonneg (price_pos h.price.1).le zero_le_one) hσ _ (hv.trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
