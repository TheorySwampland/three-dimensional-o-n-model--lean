module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window

/-! Average over a finite family of radii. For the cross term and
the two short legs on one side, each ordered pair of distinct radii
has a limit. The bounded diagonal contributes a vanishing fraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage atom sum)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {b : ℕ → ℝ} {c L : ℝ}

theorem mix_sum_at (Γ : Ring.Gauge) (B : Finset ℝ) (a : Stage) (F : Site → Site → ℝ) :
    sum (mixAt Γ B a) (fun i => sum (mixAt Γ B a) (F i)) =
      mean B (fun s => mean B (fun r => sum (shortAt Γ s a)
        (fun i => sum (shortAt Γ r a) (F i)))) := by
  rw [sum_mix_at]
  refine congrArg (mean B) (funext fun s => ?_)
  rw [Cloud.sum_comm]
  rw [sum_mix_at]
  exact congrArg (mean B) (funext fun r => Cloud.sum_comm _ _ _)

private theorem mix_sum (Δ : ℝ) (B : Finset ℝ) (a : Stage) (F : Site → Site → ℝ) :
    sum (mix Δ B a) (fun i => sum (mix Δ B a) (F i)) =
      mean B (fun s => mean B (fun r => sum (short Δ s a)
        (fun i => sum (short Δ r a) (F i)))) :=
  mix_sum_at (Ring.homogeneous Δ) B a F

theorem mix_limit {F : Stage → Dose → Dose → ℝ}
    (hF : ∀ a u v, F a u v = sum u (fun i => sum v (fun j => F a (atom i) (atom j))))
    (hs : ∀ a u v, 0 ≤ u → 0 ≤ v → F a u v = F a v u)
    (hd : ∃ M : ℝ, ∀ᶠ p in phase, |F p.2 (short Δ p.1 p.2) (short Δ p.1 p.2)| ≤ M)
    (hf : Tendsto (fun p => F p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2)) double (𝓝 L)) :
    Tendsto (fun p => F p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2)) spread (𝓝 L) := by
  refine (quadratic_limit (F := fun s r a => F a (short Δ s a) (short Δ r a)) hd hf
    (hf.congr fun _ => hs _ _ _ (short_nonneg _ _ _) (short_nonneg _ _ _))).congr fun p => ?_
  simp only [hF p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2),mix_sum]
  exact congrArg (mean p.1) (funext fun s => congrArg (mean p.1) (funext fun r => hF _ _ _))

theorem short_edges (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hp : 0 < c) :
    Edges phase (fun p => direct ν z c p.2 (short Δ p.1 p.2))
      (fun p => reverse ν z c p.2 (short Δ p.1 p.2)) (powerKernel Δ 0 (image c)) :=
  (short_thin h.lower h.upper).edges h hg hu hp (short_unit h hg hu)

theorem mix_edges (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hp : 0 < c) :
    Edges spread (fun p => direct ν z c p.2 (mix Δ p.1 p.2))
      (fun p => reverse ν z c p.2 (mix Δ p.1 p.2)) (powerKernel Δ 0 (image c)) :=
  (mix_thin h.lower h.upper).edges h hg hu hp (mix_unit h hg hu)

theorem contact_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) :
    Tendsto (fun p => contact ν z p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      double (𝓝 (slope ν z Δ)) := by
  rw [← one_mul (slope ν z Δ)]
  refine compare h hg hu hc zero_lt_one
    (f := fun x y => Pole.leg ν z Δ x y / powerKernel Δ 0 x) (g := fun _ => 1)
    (contact_sum ν z) (edge_sum ν z) ?_ ?_ ?_ (short_unit h hg hu)
  · intro x y i j hi hj hx _ hy hxy
    exact contact_atom h hg hu hc hi hj hx hy (fun e => hxy.ne' (congrFun e 0))
  · intro x i hi hx _
    exact edge_atom h hg hu hi (fun e => hx.ne' (congrFun e 0))
  · intro x hx _
    exact moving_contact h hg hu hc (fun e => hx.ne' (congrFun e 0))

theorem cross_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      double (𝓝 (powerKernel Δ 0 (image c) * slope ν z Δ * slope ν z Δ)) := by
  refine compare h hg hu hc hp (f := kernel ν z Δ c) (g := Pole.leg ν z Δ (image c))
    (cross_sum ν z c) (single_sum ν z c) ?_ ?_ ?_ (single_limit h hg hu hc hp)
  · intro x y i j hi hj hx hxc hy hyx
    exact cross_atom h hg hu hc hi hj hx hxc hy (hyx.trans hxc)
  · intro x i hi hx hxc
    exact single_atom h hg hu hc hi hx (by linarith only [hp,hxc])
  · exact fun hx hxc => moving_cross h hg hu hc hx hxc

theorem contact_mix (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) :
    Tendsto (fun p => contact ν z p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2))
      spread (𝓝 (slope ν z Δ)) :=
  mix_limit (contact_sum ν z) (fun a _ _ => contact_comm h.toRegular a)
    (Edges.contact_bound h.toRegular (short_edges h hg hu zero_lt_one)) (contact_limit h hg hu hc)

theorem cross_mix (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2))
      spread (𝓝 (powerKernel Δ 0 (image c) * slope ν z Δ * slope ν z Δ)) :=
  mix_limit (cross_sum ν z c) (fun a _ _ => cross_comm h.toRegular c a)
    (Edges.cross_bound h.toRegular (short_edges h hg hu hp)) (cross_limit h hg hu hc hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
