module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Links
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound

/-! Bounds on neutral packets on a thermal row use the weighted
pairing estimate for the active state at that mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Packet

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open Length.Return (Active Path Control)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Gauge} {u r : ℝ} {n : ℕ}
    {A B : List Site} {w : Site}

theorem weighted (hν : Active ν) (z : UnitFn) (n : ℕ)
    (P N : List Site) (f g : Site → ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (he : ∀ i ∈ P, ∀ j ∈ N, link ν z n i j ≤ f i * g j) :
    Cloud.site ν z n P N ≤ (P.length.factorial : ℝ) * (P.map f).prod * (N.map g).prod := by
  have h := hν.table_result z n Cloud.atom Cloud.atom Cloud.atom_nonneg Cloud.atom_nonneg
  have hb := h.weighted_bound P N f g hf hg (fun i hi j hj => by
    rw [Cloud.table_atom, Length.Return.Odd.site_pair hν]
    exact he i hi j hj)
  rw [h.norm_eq, Cloud.table_atom] at hb
  exact hb

theorem site_bound (hν : Active ν)
    (hu : 0 < u) (h : A.length = B.length)
    (hl : ∀ i ∈ A, ∀ j ∈ B, |link ν z n i j| ≤ 256 * Γ.rate u) :
    |Cloud.site ν z n A B| ≤ Stress.Fusion.Odd.weight B.length * (Γ.rate u) ^ B.length := by
  have ht := Γ.pos hu
  have hb := weighted hν z n A B (fun _ => 1) (fun _ => 256*Γ.rate u)
    (fun _ => zero_le_one) (fun _ => by positivity)
    (fun i hi j hj => by rw [one_mul]; exact (le_abs_self _).trans (hl i hi j hj))
  rw [abs_of_nonneg (Length.Return.Odd.site_nonneg hν ..)]
  simpa only [Stress.Fusion.Odd.weight, List.map_const', List.prod_replicate, one_pow, mul_one, h, mul_pow,
    mul_assoc] using hb

variable {μ : Path}

theorem separated_link (hc : Control μ z Γ) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ i j : Site, u / 4 ≤ dist (point n i) (point n j) →
      |link (μ n) z n i j| ≤ 256 * Γ.rate u := by
  filter_upwards [hc.edge (by positivity : 0 < u / 4)] with n hn i j hij
  have h₀ : 0 ≤ link (μ n) z n i j :=
    mul_nonneg (sq_nonneg _) ((hc.free n).twoPoint_nonneg _)
  rw [abs_of_nonneg h₀]
  exact (hn i j hij).trans (by linarith only [hc.quarter hu, Γ.pos hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Packet
