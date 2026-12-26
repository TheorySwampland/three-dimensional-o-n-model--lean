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
open Lower (short short_nonneg shortAt mix mixAt mean Edges direct reverse image contact cross
  contact_sum contact_swap cross_sum cross_comm_at single_sum edge_sum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {q : Cycle} {c L : ℝ}

variable {Γ : Ring.Gauge}

theorem mix_limit_at {F : Stage → Dose → Dose → ℝ}
    (hF : ∀ a u v, F a u v = sum u (fun i => sum v (fun j => F a (atom i) (atom j))))
    (hs : ∀ a s r, F a (shortAt Γ s a) (shortAt Γ r a) =
      F a (shortAt Γ r a) (shortAt Γ s a))
    (hd : ∃ M : ℝ, ∀ᶠ p in q.phase, |F p.2 (shortAt Γ p.1 p.2) (shortAt Γ p.1 p.2)| ≤ M)
    (hf : Tendsto (fun p => F p.2.2 (shortAt Γ p.1 p.2.2) (shortAt Γ p.2.1 p.2.2))
      q.double (𝓝 L)) :
    Tendsto (fun p => F p.2 (mixAt Γ p.1 p.2) (mixAt Γ p.1 p.2)) q.spread (𝓝 L) := by
  refine (q.quadratic_limit (F := fun s r a => F a (shortAt Γ s a) (shortAt Γ r a)) hd hf
    (hf.congr fun _ => hs _ _ _)).congr fun p => ?_
  simp only [hF p.2 (mixAt Γ p.1 p.2) (mixAt Γ p.1 p.2), Lower.mix_sum_at]
  exact congrArg (mean p.1) (funext fun s => congrArg (mean p.1) (funext fun r => hF _ _ _))

theorem short_edges_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Edges q.phase (fun p => direct ν z c p.2 (shortAt Γ p.1 p.2))
      (fun p => reverse ν z c p.2 (shortAt Γ p.1 p.2)) (Γ.kernel 0 (image c)) :=
  (short_thin_at q h.control).edges_at h.toSampleAt hp (short_unit_at h)

theorem mix_edges_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Edges q.spread (fun p => direct ν z c p.2 (mixAt Γ p.1 p.2))
      (fun p => reverse ν z c p.2 (mixAt Γ p.1 p.2)) (Γ.kernel 0 (image c)) :=
  (mix_thin_at q h.control).edges_at h.toSampleAt hp (mix_unit_at h)

theorem contact_limit_at (h : SelectedAt ν S z μ Γ q) :
    Tendsto (fun p => contact ν z p.2.2 (shortAt Γ p.1 p.2.2) (shortAt Γ p.2.1 p.2.2))
      q.double (𝓝 (q.slopeAt ν z Γ)) := by
  rw [← one_mul (q.slopeAt ν z Γ)]
  refine compare_at h zero_lt_one
    (f := fun x y => Leg.legAt q.main ν z Γ x y / Γ.kernel 0 x) (g := fun _ => 1)
    (contact_sum ν z) (edge_sum ν z) ?_ ?_ ?_ (short_unit_at h)
  · intro x y i j hi hj hx _ hy hxy
    exact contact_atom_at h.toSampleAt hi hj hx hy (fun e => hxy.ne' (congrFun e 0))
  · intro x i hi hx _
    exact edge_atom_at h.toSampleAt hi (fun e => hx.ne' (congrFun e 0))
  · intro K hK x hx _
    exact moving_contact_at h.toSampleAt hK (fun e => hx.ne' (congrFun e 0))

theorem cross_limit_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2.2 (shortAt Γ p.1 p.2.2) (shortAt Γ p.2.1 p.2.2))
      q.double (𝓝 (Γ.kernel 0 (image c) * q.slopeAt ν z Γ * q.slopeAt ν z Γ)) := by
  refine compare_at h hp (f := kernelAt q.main ν z Γ c) (g := Leg.legAt q.main ν z Γ (image c))
    (cross_sum ν z c) (single_sum ν z c) ?_ ?_ ?_ (single_limit_at h hp)
  · intro x y i j hi hj hx hxc hy hyx
    exact cross_atom_at h.toSampleAt hi hj hx hxc hy (hyx.trans hxc)
  · intro x i hi hx hxc
    exact single_atom_at h.toSampleAt hi hx (by linarith only [hp,hxc])
  · exact fun hK _ hx hxc => moving_cross_at h.toSampleAt hK hx hxc

theorem contact_mix_at (h : SelectedAt ν S z μ Γ q) :
    Tendsto (fun p => contact ν z p.2 (mixAt Γ p.1 p.2) (mixAt Γ p.1 p.2))
      q.spread (𝓝 (q.slopeAt ν z Γ)) :=
  mix_limit_at (contact_sum ν z) (fun a _ _ => contact_swap ν z a _ _)
    (Edges.contact_bound_at (short_edges_at h zero_lt_one)) (contact_limit_at h)

theorem cross_mix_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2 (mixAt Γ p.1 p.2) (mixAt Γ p.1 p.2))
      q.spread (𝓝 (Γ.kernel 0 (image c) * q.slopeAt ν z Γ * q.slopeAt ν z Γ)) :=
  mix_limit_at (cross_sum ν z c) (fun a _ _ => cross_comm_at h.free z c a _ _)
    (Edges.cross_bound_at (short_edges_at h hp)) (cross_limit_at h hp)

theorem mix_limit {F : Stage → Dose → Dose → ℝ}
    (hF : ∀ a u v, F a u v = sum u (fun i => sum v (fun j => F a (atom i) (atom j))))
    (hs : ∀ a u v, 0 ≤ u → 0 ≤ v → F a u v = F a v u)
    (hd : ∃ M : ℝ, ∀ᶠ p in q.phase, |F p.2 (short Δ p.1 p.2) (short Δ p.1 p.2)| ≤ M)
    (hf : Tendsto (fun p => F p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      q.double (𝓝 L)) :
    Tendsto (fun p => F p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2)) q.spread (𝓝 L) :=
  mix_limit_at (Γ := Ring.homogeneous Δ) hF
    (fun a _ _ => hs a _ _ (short_nonneg _ _ _) (short_nonneg _ _ _)) hd hf

theorem short_power (Δ : ℝ) : shortAt (Ring.homogeneous Δ) = short Δ := rfl
theorem mix_power (Δ : ℝ) : mixAt (Ring.homogeneous Δ) = mix Δ := rfl
theorem kernel_power (Δ : ℝ) : (Ring.homogeneous Δ).kernel = powerKernel Δ := rfl

theorem short_edges (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Edges q.phase (fun p => direct ν z c p.2 (short Δ p.1 p.2))
      (fun p => reverse ν z c p.2 (short Δ p.1 p.2)) (powerKernel Δ 0 (image c)) := by
  simpa only [short_power, kernel_power] using short_edges_at h.general hp

theorem mix_edges (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Edges q.spread (fun p => direct ν z c p.2 (mix Δ p.1 p.2))
      (fun p => reverse ν z c p.2 (mix Δ p.1 p.2)) (powerKernel Δ 0 (image c)) := by
  simpa only [mix_power, kernel_power] using mix_edges_at h.general hp

theorem contact_limit (h : Selected ν S z μ Δ q) :
    Tendsto (fun p => contact ν z p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      q.double (𝓝 (q.slope ν z Δ)) := by
  simpa only [slope_power, short_power] using contact_limit_at h.general

theorem cross_limit (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      q.double (𝓝 (powerKernel Δ 0 (image c) * q.slope ν z Δ * q.slope ν z Δ)) := by
  simpa only [slope_power, short_power, kernel_power] using cross_limit_at h.general hp

theorem contact_mix (h : Selected ν S z μ Δ q) :
    Tendsto (fun p => contact ν z p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2))
      q.spread (𝓝 (q.slope ν z Δ)) := by
  simpa only [slope_power, mix_power] using contact_mix_at h.general

theorem cross_mix (h : Selected ν S z μ Δ q) (hp : 0 < c) :
    Tendsto (fun p => cross ν z c p.2 (mix Δ p.1 p.2) (mix Δ p.1 p.2))
      q.spread (𝓝 (powerKernel Δ 0 (image c) * q.slope ν z Δ * q.slope ν z Δ)) := by
  simpa only [slope_power, mix_power, kernel_power] using cross_mix_at h.general hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
