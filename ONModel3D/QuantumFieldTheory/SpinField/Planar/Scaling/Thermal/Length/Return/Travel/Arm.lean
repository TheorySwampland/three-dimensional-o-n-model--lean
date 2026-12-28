module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateArm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Stable

/-! Slot positivity and comparison of an entire arm with one moving
label, at an arbitrary temperature of a mesh row. Periodic tables
converge by uniqueness of the isotropic phase at that temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Filter StatisticalMechanics.PhaseDiagram Decay
open Duration (Window push_nonneg)
open Graph.State (arm mass share image)
open Newton.Reconstruction (limit_table)
open scoped Topology

variable {ν : Collision.State} {β : ℝ}

theorem window_positive (hν : Active ν) : Duration.Positive 0 1 ν := by
  obtain ⟨β,hβ,rfl⟩ := hν
  intro P M hP hM
  refine ge_of_tendsto' (limit_table hβ.1 P M) fun k =>
    Product.table_nonneg (N := 2) (by decide : (0:Fin 2) ≠ 1) (fun _ => hβ.1.le) (fun f hf => ?_) fun f hf => ?_
  · obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hP v hv)
  · obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hM v hv)

private theorem arm_limit (hb : 0 < β) (p : Window) (k : ℕ) (q : Window) :
    Tendsto (fun n => Graph.arm (N := 2) Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β)
      (0 : Fin 2) 1 (image n p) k (image n q)) atTop (𝓝 (arm 0 1 (XY.freeState β) p k q)) := by
  have ht := limit_table hb (Multiset.replicate k p) (Multiset.replicate k q)
  simpa only [Graph.arm,Graph.mass,arm,mass,image,Multiset.map_replicate,
    Multiset.card_replicate] using ht.div_const (k.factorial : ℝ)

private theorem share_limit (hb : 0 < β) (p : Window) (k : ℕ) (W q : Window)
    (hA : 0 < arm 0 1 (XY.freeState β) p k W) :
    Tendsto (fun n => Graph.share (N := 2) Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β)
      (0 : Fin 2) 1 (image n p) k (image n W) (image n q)) atTop
      (𝓝 (share 0 1 (XY.freeState β) p k W q)) := by
  have h₁ := limit_table hb (Multiset.replicate k p) (q ::ₘ Multiset.replicate (k-1) W)
  have h₂ := limit_table hb (Multiset.replicate k p) (Multiset.replicate k W)
  simp only [Multiset.map_replicate,Multiset.map_cons] at h₁ h₂
  refine h₁.div h₂ fun h₀ => hA.ne' ?_
  simp only [arm,mass,Multiset.card_replicate,h₀,zero_div]

theorem arm_le (hν : Active ν) {p W q : Window} (hp : 0 ≤ p)
    (hW : 0 ≤ W) (hq : 0 ≤ q) {k : ℕ} (hk : 1 ≤ k) (hA : 0 < arm 0 1 ν p k W) :
    arm 0 1 ν p k q / arm 0 1 ν p k W ≤ share 0 1 ν p k W q ^ k := by
  obtain ⟨β,hβ,rfl⟩ := hν
  have hl := arm_limit hβ.1 p k W
  refine le_of_tendsto_of_tendsto ((arm_limit hβ.1 p k q).div hl hA.ne')
    ((share_limit hβ.1 p k W q hA).pow k) ?_
  filter_upwards [hl.eventually (lt_mem_nhds hA)] with n hn
  exact Graph.Source.arm_le (N := 2) (by decide : (0:Fin 2) ≠ 1) (fun _ => hβ.1.le) (push_nonneg _ hp)
    (push_nonneg _ hW) (push_nonneg _ hq) hk hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
