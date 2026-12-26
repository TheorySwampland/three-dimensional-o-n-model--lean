module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! At fixed radius every moving choice of sites in the smaller
cube has its limit strictly inside the improved region. The same
tolerance controls these sites and the entire shell simultaneously. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage mesh_limit)
open Collision.Ring (cube avg)
open NonGaussian.Harmonic.Spatial (point)
open Lower (zone)
open Pole (tip)
open scoped Topology

theorem average (U : Tail) {θ : Point 2} {Δ r σ δ κ ε : ℝ} (ht : dist θ tip < 1/128)
    (hr : 0 < r) (hs : 0 < σ) (hs' : σ ≤ 1/128) (hd : 2*σ < δ)
    (hk : 0 < κ) (hε : 0 < ε) {F : Stage → Site → ℝ} {g : Point 2 → ℝ}
    (hb : ∀ x ∈ (zone Δ r).region, 0 ≤ g x ∧ g x ≤ 2)
    (he : ∀ x, dist x (r • θ) < r*δ → g x ≤ 2 - κ)
    (hl : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => F a (i a)) (stage U : Filter Stage) (𝓝 (g x))) :
    ∀ᶠ a in (stage U : Filter Stage),
      -1 ≤ avg a.2 (zone Δ r).center (zone Δ r).width (F a) ∧
      avg a.2 (zone Δ r).center (zone Δ r).width (F a) ≤ 2 + ε - σ^3 * κ := by
  have hm := mesh_limit.mono_left (cluster_le U)
  have hin := hm.eventually (cube_inside Δ ht hr hs hs')
  have hu : ∀ᶠ a in (stage U : Filter Stage), ∀ i ∈ (zone Δ r).sites a.2,
      -1 ≤ F a i ∧ F a i ≤ 2 + ε := by
    refine eventual_uniform U (S := fun a => (zone Δ r).sites a.2)
      (H := fun a i => -1 ≤ F a i ∧ F a i ≤ 2 + ε) ?_
    intro i hi
    obtain ⟨x,hx,hix⟩ := Layers.zone_compact U hr hi
    have h := hl x hx i hix
    exact (h.eventually_const_le (neg_one_lt_zero.trans_le (hb x hx).1)).and
      (h.eventually_le_const ((hb x hx).2.trans_lt (lt_add_of_pos_right _ hε)))
  have hv : ∀ᶠ a in (stage U : Filter Stage), ∀ i ∈ cube a.2 (r • θ) (r*σ),
      F a i ≤ 2 + ε - κ := by
    refine eventual_uniform U (S := fun a => cube a.2 (r • θ) (r*σ))
      (H := fun a i => F a i ≤ 2 + ε - κ) ?_
    intro i hi
    have hi' : ∀ᶠ a in (stage U : Filter Stage), i a ∈ (zone Δ r).sites a.2 :=
      (hin.and hi).mono fun _ ha => ha.1 ha.2
    obtain ⟨x,hx,hix⟩ := Layers.zone_compact U hr hi'
    have hx' : dist x (r • θ) ≤ 2 * (r*σ) := by
      refine le_of_tendsto (hix.dist tendsto_const_nhds) ?_
      filter_upwards [hm.eventually (Ring.cube_near (mul_pos hr hs)), hi] with a ha hi
      exact ha _ _ hi
    have hnear : dist x (r • θ) < r*δ :=
      hx'.trans_lt (by rw [mul_left_comm]; exact mul_lt_mul_of_pos_left hd hr)
    exact (hl x hx i hix).eventually_le_const (by linarith only [he x hnear, hε])
  filter_upwards [hu, hv, hin, hm.eventually (portion Δ θ hr hs)] with a ha hb hi hc
  refine ⟨?_, avg_strict hk hi hc (fun i h => (ha i h).2) hb⟩
  exact (Ring.avg_const _ _ _ (-1)).symm.trans_le (Ring.avg_mono fun i h => (ha i h).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell
