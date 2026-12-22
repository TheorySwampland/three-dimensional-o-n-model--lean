module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Block
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Bound

/-! Enclose both words in boxes of a fixed physical radius. Rounding either the centers or the individual points does not change the limiting separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open Spatial
variable {L : ℕ} {Z : Point 2}

theorem large (X : Config 2 k) : ∀ᶠ L : ℕ in atTop, ∀ i, ‖X i‖ < L :=
  eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)

theorem fits (hv : Tendsto v f atTop) (hX : Clear X t) (hb : ∀ i, ‖X i‖ < L) :
    ∀ᶠ a in f, Fits 0 (L*2^(v a)) (t*(2:ℝ)^(v a)) (index (v a) ∘ X) := by
  have he := lift_index hv X
  have hh := eventually_all.mpr fun i => (he i).norm.eventually (gt_mem_nhds (hb i))
  filter_upwards [he.gap hX,hh] with a hg ha
  refine ⟨fun i => ?_,hg⟩
  have hm : ‖point (v a) (index (v a) (X i))‖ < L := ha i
  rw [Volume.snap_norm,div_lt_iff₀ (by positivity)] at hm
  rw [dist_zero_right]
  push_cast
  exact hm.le

theorem distant (hv : Tendsto v f atTop) (hZ : 8*(L:ℝ) < ‖Z‖) :
    ∀ᶠ a in f, ‖Z‖ / 2 * (2:ℝ)^(v a) < dist (0:Site) (index (v a) Z) := by
  have hp : 0 < ‖Z‖ := lt_of_le_of_lt (by positivity) hZ
  filter_upwards [(grid_limit hv (tendsto_const_nhds (x := Z))).norm.eventually
    (lt_mem_nhds (half_lt_self hp))] with a ha
  rw [dist_comm,dist_zero_right]
  exact (lt_div_iff₀ (by positivity)).mp (by rwa [Volume.snap_norm] at ha)

theorem separate (hx : Function.Injective X) (hy : Function.Injective Y)
    (hX : ∀ i, ‖X i‖ < L) (hY : ∀ i, ‖Y i‖ < L) (hZ : 8*(L:ℝ) < ‖Z‖) :
    Function.Injective (Fin.append X (fun i => Z + Y i)) := by
  apply Fin.append_injective_iff.mpr
  refine ⟨hx,fun _ _ he => hy (add_left_cancel he),?_⟩
  intro i j he
  have hh := norm_sub_le (X i) (Y j)
  rw [he,add_sub_cancel_right,← he] at hh
  linarith only [hh,hZ,hX i,hY j,Nat.cast_nonneg (α := ℝ) L]

theorem translated (hv : Tendsto v f atTop) (Y : Config 2 l) (Z : Point 2) :
    Lift f v (fun a j => index (v a) Z + index (v a) (Y j)) (fun j => Z + Y j) := by
  intro j
  simp only [point_add]
  exact (grid_limit hv tendsto_const_nhds).add (grid_limit hv tendsto_const_nhds)

theorem together (hv : Tendsto v f atTop) (X : Config 2 k) (Y : Config 2 l) (Z : Point 2) :
    Lift f v (fun a => Fin.append (index (v a) ∘ X) (fun j => index (v a) Z + index (v a) (Y j)))
      (Fin.append X (fun j => Z + Y j)) := by
  intro i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact lift_index hv X b
  simp only [Fin.append_right]
  exact translated hv Y Z b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
