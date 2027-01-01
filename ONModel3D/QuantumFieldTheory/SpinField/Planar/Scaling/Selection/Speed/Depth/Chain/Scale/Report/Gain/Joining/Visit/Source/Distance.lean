module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Tiny
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Compact

/-! A compact family of separated configurations fits a single tuned period scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point Config radius)
open Joint.Detect (tiny)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {n : ℕ} {S : Set (Config 2 n)}

theorem common_unit (F : Frame κ) (a : Fin n → Fin 2)
    (hS : IsCompact S) (hi : ∀ x ∈ S, Function.Injective x) :
    ∃ d : Spacing, ∀ x ∈ S, Legal F.protect F.ratio.val (tiny (raw a x) d).2 ∧
      F.Tuned (tiny (raw a x) d) := by
  have ht : Tendsto (fun k => F.protect * (F.finer k).val + F.protect * (F.finer k).val)
      atTop (𝓝 0) := by
    have hh := (Joint.Detect.fine F).const_mul F.protect
    simpa only [mul_zero,add_zero] using hh.add hh
  have hp : ∀ i j : Fin n, ∀ᶠ k in atTop, ∀ x ∈ S, i ≠ j →
      F.protect * (F.finer k).val + F.protect * (F.finer k).val <
        radius (x i - x j) := by
    intro i j
    by_cases hj : i = j
    · exact Eventually.of_forall fun _ _ _ h => False.elim (h hj)
    by_cases hs : S.Nonempty
    · let f := fun x : Config 2 n => radius (x i - x j)
      have hc : Continuous f :=
        Stress.Geometry.continuous_radius.comp ((continuous_apply i).sub (continuous_apply j))
      obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hs hc.continuousOn
      have h₀ : 0 < f x := Stress.Geometry.radius_pos (sub_ne_zero.mpr ((hi x hx).ne hj))
      exact (ht.eventually_lt_const h₀).mono fun _ h y hy _ => h.trans_le (hmin hy)
    exact Eventually.of_forall fun _ x hx => (hs ⟨x,hx⟩).elim
  obtain ⟨k,hk⟩ := (eventually_all.mpr fun i => eventually_all.mpr (hp i)).exists
  exact ⟨F.finer k,fun x hx => ⟨fun i j h => Or.inl (hk i j x hx h),
    fun _ => Slot.tuned_of_power F (Joint.Detect.lattice F k)⟩⟩

theorem common_radius (d : Spacing) (hS : IsCompact S) :
    ∃ D : ℝ, d.val ≤ D ∧ ∀ x ∈ S,
      (∀ i, radius (x i - 0) ≤ D) ∧ ∀ i j, radius (x i - x j) ≤ D := by
  have bound (f : Config 2 n → Point 2) (hf : Continuous f) :
      ∀ᶠ D : ℝ in atTop, ∀ x ∈ S, radius (f x) ≤ D := by
    obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
      (Stress.Geometry.continuous_radius.comp hf).continuousOn
    exact (eventually_ge_atTop B).mono fun _ h x hx =>
      (le_abs_self _).trans ((hB x hx).trans h)
  have ha := eventually_all.mpr fun i : Fin n =>
    bound (fun x => x i - 0) ((continuous_apply i).sub continuous_const)
  have hb := eventually_all.mpr fun i : Fin n => eventually_all.mpr fun j : Fin n =>
    bound (fun x => x i - x j) ((continuous_apply i).sub (continuous_apply j))
  obtain ⟨D,hD,ha,hb⟩ := ((eventually_ge_atTop d.val).and (ha.and hb)).exists
  exact ⟨D,hD,fun x hx => ⟨fun i => ha i x hx,fun i j => hb i j x hx⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
