module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Map
import Mathlib.Tactic.FunProp

/-! Compactness keeps transported sources outside the observing sphere.
A small positive gap on nonzero values passes to the closed support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}

open Cayley (Far)

def gap (t : ℝ) (z : Coord) := z.sq - (1+|t|)*z.unit

theorem remains {A : ℝ → Coord → Coord} {p : ℝ → Test Q c}
    (hf : Far f) (he : ∀ z, A 0 z = z)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ f (p t) (A t))
    (hc : ∀ x, ContinuousAt (fun z : ℝ × Point 2 => gap z.1 (A z.1 (atScale z.2 1))) (0,x))
    (hs : ∀ t x r, gap t (A t (atScale x r)) = r * gap t (A t (atScale x 1))) :
    ∀ᶠ t in 𝓝 (0:ℝ), Far (p t) := by
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ tsupport ⇑f.f, 0 < gap t (A t (atScale x 1)) := by
    refine IsCompact.eventually_forall_of_forall_eventually f.support fun x hx => ?_
    refine (hc x).eventually_const_lt ?_
    simpa only [he,gap,atScale,abs_zero,add_zero,one_mul,sub_pos] using hf x hx
  filter_upwards [h,hp] with t ht hg
  by_cases hz : t = 0
  · subst t
    rw [ht.unique ((Maps.identity Δ f).replace fun z => (he z).symm)]
    exact hf
  have hu : tsupport ⇑(p t).f ⊆ {x | 1+|t| ≤ Cayley.height x} := by
    have hc' : Continuous Cayley.height := by
      rw [show Cayley.height = _ from funext Cayley.square]
      fun_prop
    refine closure_minimal ?_ (isClosed_le continuous_const hc')
    intro x hx
    obtain ⟨_,⟨y,r,hr,rfl,hy,_⟩,he'⟩ := ht.onto _ _
      ((ray_iff (Δ := Δ) one_pos).mpr ⟨show (p t).f x ≠ 0 from hx,rfl⟩)
    have hh := mul_pos hr (hg y (subset_closure hy))
    rw [← hs,he'] at hh
    simp only [gap,atScale,one_mul,mul_one,sub_pos] at hh
    exact hh.le
  exact fun x hx => (lt_add_of_pos_right 1 (abs_pos.mpr hz)).trans_le (hu hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
