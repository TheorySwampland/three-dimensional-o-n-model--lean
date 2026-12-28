module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Small

/-!
# Reading the leading coefficient as a flux insertion

A radial reading at the simple pole intertwines rotations. Higher
multipoles only require a dilation reading. The same argument allows
the coefficient to live in an enlarged space of insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open Grading

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action W} {R : Grading.Action V} {B : Form V}
    {d δ : ℝ} {m j : ℕ} {w : W} {v : V}

variable {f g : Space → ℝ} {r : ℝ}

/-- Test a coefficient by a linear functional on the extracted insertion.
Only the simple pole has to be equivariant. -/
def Captured (A : Grading.Action W) (R : Grading.Action V) (w : W)
    (d δ : ℝ) (f : Space → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a, Reading f j a →
    (j = 1 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → a u = a v) →
    ∀ y, ‖y‖ = 1 → ∃ (C : W →ₗ[ℝ] V) (L : V →ₗ[ℝ] ℝ),
      R.D (C w) = (d+δ-j) • C w ∧
      (j = 1 → ∀ i z, C (A.T i z) = R.T i (C z)) ∧ a y = L (C w)

theorem Captured.silent (hc : Captured A R w d δ f) (hf : Floor R) (hb : R.Radial B)
    (h : R.Law) (hδ : 1/2 < δ) (hδ' : δ < 1) (he : Endpoint m d) (hs : A.Spin m w) :
    Silent f := by
  intro j hj hj' a ha hrot y hy
  obtain ⟨C,L,hd,hu,hv⟩ := hc j hj hj' a ha hrot y hy
  rw [hv,hf.no_residue hb h hδ hδ' he hs hj C hd hu,map_zero]

theorem Expansion.bounded (hex : Expansion f g r) (hg : Bounded g r)
    (hr : 0 < r) (hs : Silent f) : Bounded f r := by
  obtain ⟨C,hC,hg'⟩ := hg
  refine ⟨C,hC,fun x hx hu => ?_⟩
  rw [hex.remove ⟨C,hC,hg'⟩ hr hs hx hu]
  exact hg' _ hx hu

theorem Bounded.small (hg : Bounded g r) (hr : 0 < r) :
    SmallAt (fun x => |g x|) 0 := by
  obtain ⟨C,_,hc⟩ := hg
  have ht : Tendsto (fun x : Space => ‖x‖ * C) (𝓝[≠] 0) (𝓝 0) := by
    have hn : Tendsto (fun x : Space => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [norm_zero,zero_mul] using hn.norm.mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg dist_nonneg
    (abs_nonneg _)) ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : Space) hr)] with x hx h
  rw [dist_zero_right]
  exact mul_le_mul_of_nonneg_left (hc x (norm_pos_iff.mpr hx)
    (mem_ball_zero_iff.mp h)) (norm_nonneg _)

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
