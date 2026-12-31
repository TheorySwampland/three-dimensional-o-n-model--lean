module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Step.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Planes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Remove the compact source cutoff after the limit in the angular subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter Fold Limit
open scoped Topology
open UniqueCFT.Modular.Inclusion (Kinematics)

namespace Stride

open UniqueCFT.Cap (rotate)
variable {Y : ℕ → H} {j : Joint G Y}

structure Exhaust (G : Ground H) (X : H) (Y : ℕ → H) where
  kick : ∀ n, Kick G (Y n)
  common : ∀ R : ℝ, 0 < R → ∃ N, ∀ n ≥ N, Common (kick n) (kick N) R
  cyclic : ∃ r : ℝ, 0 < r ∧ Cyclic (planeNet G.net (ball 0 r)) X
  tendsto : Tendsto Y atTop (𝓝 X)

omit [CompleteSpace H] in
private theorem fix_at_limit {W : ℕ → Motion H}
    (hp : Tendsto Y atTop (𝓝 X)) (hw : ∀ n, W n (Y n) = Y n) :
    Tendsto (fun n => W n X) atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_iff_dist_tendsto_zero.mp hp)
  have ht := h.add h
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  refine (dist_triangle _ (Y n) _).trans ?_
  have he : dist (W n X) (Y n) = dist (Y n) X := by
    conv_lhs => rhs; rw [← hw n]
    rw [(W n).isometry.dist_eq,dist_comm]
  rw [he]

theorem Exhaust.axis (K : Kinematics G) (e : Exhaust G X Y)
    (h : ∀ t : ℝ, j.accepts (boost (exp t)) (Stride.axis G t)) (t : ℝ) :
    Available j X (boost (exp t)) := by
  choose W hp hn hc using fun n => (e.kick n).limit K (j.sep n) t
  obtain ⟨r,hr,hd⟩ := e.cyclic
  obtain ⟨N,hN⟩ := e.common (reach t (reach t r)) (by unfold reach; positivity)
  have he (n) (h : N ≤ n) : Agree (W n) (W N) (𝓜 (ball 0 r)) ∧
      Agree (W n)⁻¹ (W N)⁻¹ (𝓜 (ball 0 r)) := by
    have hw := (eventually_gt_atTop 0).mono fun _ hm => run_agree K hr hm (hN n h)
    exact ⟨Agree.limit (hw.mono fun _ => And.left) (hp _) (hp _),
      Agree.limit (hw.mono fun _ => And.right) (hp _).inv (hp _).inv⟩
  have hs : Settles W X := ⟨_,hd,fun A hA => ⟨_,(eventually_ge_atTop N).mono
    fun n h => (he n h).1 A hA⟩⟩
  have hi : Settles (fun n => (W n)⁻¹) X := ⟨_,hd,fun A hA => ⟨_,(eventually_ge_atTop N).mono
    fun n h => (he n h).2 A hA⟩⟩
  obtain ⟨U,hU,hx⟩ := exists_motion hs hi (fix_at_limit e.tendsto fun n => (hn n).fixed)
  exact ⟨U,⟨hx,_,W,h t,hU,hn⟩,hU.carries (.of_forall hc)⟩

theorem Exhaust.planes (K : Kinematics G) (e : Exhaust G X Y)
    (h : ∀ t : ℝ, j.accepts (boost (exp t)) (Stride.axis G t))
    (g : ∀ t : ℝ, ∃ V, j.accepts (rotate t) V ∧ ∀ n, V (Y n) = Y n) : Planes G X := by
  apply Basis.planes (j := j)
  constructor
  · intro t
    obtain ⟨V,hv,hy⟩ := g t
    have hx := tendsto_nhds_unique ((V.continuous.tendsto _).comp e.tendsto)
      (e.tendsto.congr fun n => (hy n).symm)
    refine ⟨V,⟨hx,V,fun _ => V,hv,fun _ => tendsto_const_nhds,fun n => ⟨hy n,?_⟩⟩,?_⟩
    · rw [mul_inv_cancel]
      exact Patch.one G
    intro A B ha hb hs
    rw [UniqueCFT.Entropy.Pulse.planeNet_open _ ha,UniqueCFT.Entropy.Pulse.planeNet_open _ hb,
      (j.moves hv).image _ (UniqueCFT.Geometry.Pulse.isOpen_develop ha)]
    apply G.net.mono
    rintro _ ⟨q,hq,rfl⟩
    change shadow (rotate t q) ⊆ B
    rw [shadow_turn]
    rintro _ ⟨x,hx,rfl⟩
    have he := hs x (hq hx)
    rw [plane_turn] at he
    have he' : rotation (Circle.exp (-t)) x ∈ plane ⁻¹' develop B := he
    rwa [UniqueCFT.Geometry.Pulse.plane_develop] at he'
  · intro r hr
    simpa only [Real.exp_log hr] using e.axis K h (Real.log r)

end Stride

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
