module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Diagonal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Quadratic

/-! Average both short legs over the same finite set of returning
radii. Distinct radii use the ordered two-shell limit, while the
bounded diagonal has vanishing weight in the average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Cloud (Stage atom sum)
open Replica.Free (Dose)
open Lower (short short_nonneg mix mean Edges direct reverse image contact cross
  contact_sum contact_comm cross_sum cross_comm single_sum edge_sum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {q : Cycle} {c L : ℝ}

theorem mix_limit {F : Stage → Dose → Dose → ℝ}
    (hF : ∀ a u v, F a u v = sum u (fun i => sum v (fun j => F a (atom i) (atom j))))
    (hs : ∀ a u v, 0 ≤ u → 0 ≤ v → F a u v = F a v u)
    (hd : ∃ M : ℝ, ∀ᶠ p in q.phase, |F p.2 (short Δ p.1 p.2) (short Δ p.1 p.2)| ≤ M)
    (hf : Tendsto (fun p => F p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      q.double (𝓝 L)) :
    Tendsto (fun p => F p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2)) q.spread (𝓝 L) := by
  refine (q.quadratic_limit (F := fun s r a => F a (short Δ s a) (short Δ r a)) hd hf
    (hf.congr fun _ => hs _ _ _ (short_nonneg _ _ _) (short_nonneg _ _ _))).congr fun p => ?_
  simp only [hF p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2), Lower.mix_sum]
  exact congrArg (mean p.1) (funext fun s => congrArg (mean p.1) (funext fun r => hF _ _ _))

theorem short_edges (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Edges q.phase (fun p => direct ν z c p.2 (short Δ p.1 p.2))
      (fun p => reverse ν z c p.2 (short Δ p.1 p.2)) (powerKernel Δ 0 (image c)) :=
  (short_thin q h.lower h.upper).edges h.toSample hp (short_unit h)

theorem mix_edges (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Edges q.spread (fun p => direct ν z c p.2 (mix Δ p.1 p.2))
      (fun p => reverse ν z c p.2 (mix Δ p.1 p.2)) (powerKernel Δ 0 (image c)) :=
  (mix_thin q h.lower h.upper).edges h.toSample hp (mix_unit h)

theorem contact_limit (h : Selected ν S z μ Δ q) :
    Tendsto (fun p => contact ν z p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      q.double (𝓝 (q.slope ν z Δ)) := by
  rw [← one_mul (q.slope ν z Δ)]
  refine compare h zero_lt_one
    (f := fun x y => Leg.leg q.main ν z Δ x y / powerKernel Δ 0 x) (g := fun _ => 1)
    (contact_sum ν z) (edge_sum ν z) ?_ ?_ ?_ (short_unit h)
  · intro x y i j hi hj hx _ hy hxy
    exact contact_atom h.toSample hi hj hx hy (fun e => hxy.ne' (congrFun e 0))
  · intro x i hi hx _
    exact edge_atom h.toSample hi (fun e => hx.ne' (congrFun e 0))
  · intro x hx _
    exact moving_contact h.toSample (fun e => hx.ne' (congrFun e 0))

theorem cross_limit (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      q.double (𝓝 (powerKernel Δ 0 (image c) * q.slope ν z Δ * q.slope ν z Δ)) := by
  refine compare h hp (f := kernel q.main ν z Δ c) (g := Leg.leg q.main ν z Δ (image c))
    (cross_sum ν z c) (single_sum ν z c) ?_ ?_ ?_ (single_limit h hp)
  · intro x y i j hi hj hx hxc hy hyx
    exact cross_atom h.toSample hi hj hx hxc hy (hyx.trans hxc)
  · intro x i hi hx hxc
    exact single_atom h.toSample hi hx (by linarith only [hp,hxc])
  · exact fun hx hxc => moving_cross h.toSample hx hxc

theorem contact_mix (h : Selected ν S z μ Δ q) :
    Tendsto (fun p => contact ν z p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2))
      q.spread (𝓝 (q.slope ν z Δ)) :=
  mix_limit (contact_sum ν z) (fun a _ _ => contact_comm h.toRegular a)
    (Edges.contact_bound h.toRegular (short_edges h zero_lt_one)) (contact_limit h)

theorem cross_mix (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2))
      q.spread (𝓝 (powerKernel Δ 0 (image c) * q.slope ν z Δ * q.slope ν z Δ)) :=
  mix_limit (cross_sum ν z c) (fun a _ _ => cross_comm h.toRegular c a)
    (Edges.cross_bound h.toRegular (short_edges h hp)) (cross_limit h hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
