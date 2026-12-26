module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter

/-! For every fixed inner point take the selected outward return first.
When the limiting reading is independent of the remote radius, the
outer filter can be eliminated using its nontriviality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open scoped Topology

variable (q : Cycle)

def outside := (𝓝[≠] (0 : Point 2)).curry q.far

def cone := Pole.inward.curry q.far

theorem cone_le : cone q ≤ outside q :=
  fun _ hs => (mem_curry_iff.mp hs).filter_mono Pole.inward_le

theorem cone_le_full : cone q ≤ Pole.cone :=
  fun _ hs => (mem_curry_iff.mp hs).mono fun _ h => h.filter_mono q.far_le

instance : (cone q).NeBot := by
  refine neBot_iff.mpr fun h => ?_
  have he : ∀ᶠ _ in cone q, False := eventually_false_iff_eq_bot.mpr h
  obtain ⟨_, hf⟩ := (eventually_curry_iff.mp he).exists
  exact hf.exists.choose_spec

instance : (outside q).NeBot := neBot_of_le (cone_le q)

theorem cone_fst : Tendsto Prod.fst (cone q) Pole.inward :=
  Pole.cone_fst.mono_left (cone_le_full q)

theorem cone_snd : Tendsto Prod.snd (cone q) q.far :=
  tendsto_snd.mono_left curry_le_prod

theorem cone_snd_atTop : Tendsto Prod.snd (cone q) atTop :=
  (cone_snd q).mono_right q.far_le

theorem outside_fst : Tendsto Prod.fst (outside q) (𝓝[≠] (0 : Point 2)) :=
  tendsto_fst.mono_left curry_le_prod

theorem outside_snd : Tendsto Prod.snd (outside q) q.far :=
  tendsto_snd.mono_left curry_le_prod

theorem outside_snd_atTop : Tendsto Prod.snd (outside q) atTop :=
  (outside_snd q).mono_right q.far_le

theorem cone_coord : ∀ᶠ a in cone q, 0 < a.1 0 ∧ a.1 0 < 1/4 :=
  Pole.cone_coord.filter_mono (cone_le_full q)

theorem tendsto_of_cone {f : Point 2 → ℝ} {c : ℝ}
    (ht : Tendsto (fun a : Point 2 × ℝ => f a.1) (cone q) (𝓝 c)) :
    Tendsto f Pole.inward (𝓝 c) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  exact (eventually_curry_iff.mp (ht.eventually hs)).mono fun _ h => h.exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
end
