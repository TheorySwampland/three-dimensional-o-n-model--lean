module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Enclosed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Perturb

/-! Choose one sufficiently small period unit for all distinct ordinary letters in the displaced hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open Reverse (Outside product opposite)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Filter
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d : ℝ}
    {n m : ℕ} {x : Mark.Space ℝ} {u : Fin n → Leg}

def ordinary (u : Fin n → Leg) (q : Spacing) : Network.Flow.Family :=
  ⟨n,fun i => .inl ((u i).1,q,(u i).2.2)⟩

theorem ordinary_plain (u : Fin n → Leg) (q : Spacing) : Plain (ordinary u q) :=
  fun _ => rfl

theorem enclosed (G : Frame κ) (hu : Function.Injective (fun i => (u i).1))
    (hh : ∀ i, ‖(u i).1-c‖ < d) :
    ∃ q, Enclosed G c d (ordinary u q) := by
  have h₀ : Tendsto (fun k => (Slot.scale G k).val) atTop (𝓝 0) := by
    simp only [Slot.scale_val]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < G.ratio.val from one_lt_pow₀ G.period_gt G.long_pos))
  have h : Tendsto (fun k => G.protect * (Slot.scale G k).val) atTop (𝓝 0) :=
    by simpa only [mul_zero] using h₀.const_mul G.protect
  have ha : ∀ᶠ k in atTop, ∀ i, ‖(u i).1-c‖ + G.protect * (Slot.scale G k).val < d := by
    refine eventually_all.mpr fun i => (tendsto_const_nhds.add h).eventually
      (gt_mem_nhds ?_)
    rw [add_zero]
    exact hh i
  have hb : ∀ᶠ k in atTop, ∀ i j, i ≠ j → G.protect * (Slot.scale G k).val +
      G.protect * (Slot.scale G k).val < QFTInfra.Foundation.radius ((u i).1-(u j).1) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact .of_forall fun _ hn => (hn he).elim
    have hp : 0 < QFTInfra.Foundation.radius ((u i).1-(u j).1) :=
      Stress.Geometry.radius_pos (sub_ne_zero.mpr (hu.ne he))
    exact ((h.add h).eventually (gt_mem_nhds (by rw [add_zero]; exact hp))).mono fun _ hi _ => hi
  obtain ⟨k,ha,hb⟩ := (ha.and hb).exists
  refine ⟨Slot.scale G k,⟨⟨?_,?_⟩,ha⟩⟩
  · exact fun i j hij => Or.inl (hb i j hij)
  intro i
  exact Slot.tuned_of_power G (Slot.scale_lattice G k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
