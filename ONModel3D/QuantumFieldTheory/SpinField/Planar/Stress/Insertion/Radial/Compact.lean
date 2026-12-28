module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! Choose one radial chart size on a compact separated set. This places
all spectators in a compact subset of the exterior, including words with
no spectators. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B h r : ℝ} {n : ℕ}

def magnify (r : ℝ) (p : Point 2 × Config 2 n) : Config 2 n :=
  fun i => r • (p.2 i - p.1)

theorem continuous_magnify (r : ℝ) : Continuous (magnify (n := n) r) := by
  unfold magnify
  fun_prop

theorem magnify_injective {p : Point 2 × Config 2 n} (hr : 0 < r)
    (hp : Function.Injective p.2) : Function.Injective (magnify r p) :=
  fun _ _ he => hp (sub_left_inj.mp (smul_right_injective _ hr.ne' he))

theorem chart_size {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ L, ∀ i, 1 < radius (magnify r p i) := by
  have hd' (p) (hp : p ∈ L) (i : Fin n) : 0 < radius (p.2 i - p.1) :=
    radius_pos (sub_ne_zero.mpr fun he => (Fin.cons_injective_iff.mp (hd p hp)).1 ⟨i, he⟩)
  let v := fun p : Point 2 × Config 2 n => fun i => (radius (p.2 i - p.1))⁻¹
  have hv : ContinuousOn v L := by
    refine continuousOn_pi.mpr fun i => ?_
    have hc : Continuous (fun p : Point 2 × Config 2 n => p.2 i - p.1) := by fun_prop
    exact (continuous_radius.comp hc).continuousOn.inv₀ fun p hp => (hd' p hp i).ne'
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hv
  have hpos : 0 < |C| + 1 := by positivity
  refine ⟨|C| + 1, hpos, ?_⟩
  intro p hp i
  have hi := (norm_le_pi_norm (v p) i).trans ((hC p hp).trans (le_abs_self C))
  rw [magnify, radius_smul hpos.le, ← div_lt_iff₀ (hd' p hp i), one_div]
  rw [Real.norm_eq_abs] at hi
  exact ((le_abs_self (v p i)).trans hi).trans_lt (lt_add_one _)

theorem normalized_split (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hh : 0 < h)
    (hh' : r * h < 1) (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    (p : Point 2 × Config 2 n) (hp : Function.Injective p.2)
    (hd : ∀ i, 1 < radius (magnify r p i)) :
    splitStress G Δ B h A p.1 (.inl ∘ l) p.2 =
      r⁻¹ ^ (-(n : ℝ) * Δ - 3) *
        splitStress G Δ B (r * h) A 0 (.inl ∘ l) (magnify r p) := by
  have he := move_split hc (inv_pos.mpr hr) (mul_pos hr hh) A B l (magnify_injective hr hp)
    (fun i => hh'.trans (hd i)) p.1
  simpa only [magnify, inv_mul_cancel_left₀ hr.ne', inv_smul_smul₀ hr.ne',
    sub_add_cancel] using he

theorem compact_majorant (hc : G.IsConformal (fun _ => Δ))
    {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L) (hr : 0 < r)
    (hi : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2))
    (hd : ∀ p ∈ L, ∀ i, 1 < radius (magnify r p i)) (l : Fin n → Fin 2) :
    ∃ C : ℝ, ∀ p ∈ L, ‖majorant G Δ l (magnify r p)‖ ≤ C := by
  have hi' : ∀ y ∈ magnify r '' L, Function.Injective y := by
    rintro _ ⟨p, hp, rfl⟩
    exact magnify_injective hr (Fin.cons_injective_iff.mp (hi p hp)).2
  have hd' : ∀ y ∈ magnify r '' L, ∀ i, 1 < radius (y i) := by
    rintro _ ⟨p, hp, rfl⟩
    exact hd p hp
  obtain ⟨C, hC⟩ := (hL.image (continuous_magnify r)).exists_bound_of_continuousOn
    (continuousOn_majorant hc l hi' hd')
  exact ⟨C, fun p hp => hC _ ⟨p, hp, rfl⟩⟩

theorem tendsto_width (hr : 0 < r) :
    Tendsto (fun h : ℝ => r * h) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.const_mul r
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_pos hr hh

theorem tendsto_width_square (hr : 0 < r) :
    Tendsto (fun h : ℝ => (r * h) ^ 2) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((tendsto_width hr).mono_right nhdsWithin_le_nhds).pow 2
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact pow_pos (mul_pos hr (show 0 < h from hh)) _

/-- Boundedness of the packet square uses point splitting with just two
fixed magnetic spectators. -/
theorem profile_bound (hs : HasPointSplitting G Δ B) (hr : 0 < r)
    {A : Tensor} (ha : A.IsSymm) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] 0, ‖profile G Δ B A A ((r * h) ^ 2)‖ ≤ C := by
  have ht := ((profile_tendsto hs ha A).comp (tendsto_width_square hr)).norm
  exact ⟨_, (ht.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩

theorem narrow_width (hr : 0 < r) : ∀ᶠ h in 𝓝[>] 0, r * h < 1 :=
  ((tendsto_width hr).mono_right nhdsWithin_le_nhds).eventually_lt_const zero_lt_one

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
