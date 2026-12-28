module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Signed.Block

/-! A fixed folded probe exhausts the active volume with
the external sites and the signed vertical dose unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : State} (hν : Active ν) {Λ : Finset Site} {v : Dose} {p n : List Site}

theorem finite_block (hv : v.support ⊆ Λ)
    (hp : Inside Λ (p.map (Prod.mk true))) (hn : Inside Λ (n.map (Prod.mk true)))
    {F : Sample ↥Λ → ℝ} {G : Sample Site → ℝ}
    (hF : Continuous F) (he : ∀ s, F (restrict Λ s) = G s) :
    block (XY.freeLaw (temperature hν) Λ) v p n G =
      Response.block (graphOf hν Λ) (field Λ v) (localSites Λ p) (localSites Λ n) F := by
  have h := finite_mean hν Λ (((continuous_word continuous_folded
    ((localSites Λ p).map (Prod.mk true)) ((localSites Λ n).map (Prod.mk true))).mul
      (Replica.continuous_tilt (field Λ v))).mul hF)
  simp only [Pi.mul_apply, word_folded_restrict, cast_localSites hp, cast_localSites hn,
    tilt_restrict hv, he] at h
  exact h

theorem finite_block_one (hv : v.support ⊆ Λ)
    (hp : Inside Λ (p.map (Prod.mk true))) (hn : Inside Λ (n.map (Prod.mk true))) :
    block (XY.freeLaw (temperature hν) Λ) v p n 1 =
      Response.block (graphOf hν Λ) (field Λ v) (localSites Λ p) (localSites Λ n) 1 :=
  finite_block hν hv hp hn continuous_const (fun _ => rfl)

variable (v : Dose) (p n : List Site)

include hν in
theorem tendsto_block_fixed {F : Sample Site → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => block (XY.freeLaw (temperature hν) Λ) v p n F) atTop (𝓝 (block ν v p n F)) :=
  tendsto_mean hν (((continuous_word continuous_folded (p.map (Prod.mk true))
    (n.map (Prod.mk true))).mul (continuous_tilt v)).mul hF)

include hν in
theorem block_nonneg : 0 ≤ block ν v p n 1 := by
  apply ge_of_tendsto (tendsto_block_fixed hν v p n (F := 1) continuous_const)
  filter_upwards [eventually_ge_atTop v.support, inside_eventually (p.map (Prod.mk true)),
    inside_eventually (n.map (Prod.mk true))] with Λ hv hp hn
  rw [finite_block_one hν hv hp hn]
  exact Response.block_nonneg ..

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
