module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Small

/-!
# Reflected differences with finitely many exceptional positions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}
variable {S : Finset Space}

structure Regular (S : Finset Space) (f : Space → ℝ) : Prop where
  cont : ∀ z ∉ S, ContinuousAt f z
  trace : ∀ z ∉ S, TraceAt f z 0
  small : ∀ z, SmallAt f z

theorem TraceAt.reflect (h : TraceAt f (Free.reflect i y x) a) :
    TraceAt (fun z => f (Free.reflect i y z)) x a := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p,fun j => ?_,he⟩
  simp_rw [reflect_line]
  by_cases hj : j = i
  · simp only [ite_eq_left hj]
    exact (hp j).reflect
  simp only [ite_eq_right hj]
  exact hp j

open scoped Classical in
theorem Regular.difference (h : Regular S f) (i : Fin 3) (y : Space) :
    Regular (S ∪ S.image (reflect i y)) (fun t => f t - f (reflect i y t)) := by
  have hu (z : Space) (hz : z ∉ S ∪ S.image (reflect i y)) : z ∉ S ∧ reflect i y z ∉ S := by
    refine ⟨fun h => hz (Finset.mem_union_left _ h),fun h => hz (Finset.mem_union_right _ ?_)⟩
    exact Finset.mem_image.mpr ⟨_,h,reflect_twice _ _ _⟩
  constructor
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hu z hz
    exact (h.cont z h₁).sub
      ((h.cont _ h₂).comp (reflect_isometry i y).continuous.continuousAt)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hu z hz
    simpa only [sub_zero] using (h.trace z h₁).sub (h.trace _ h₂).reflect
  · exact fun z => (h.small z).sub ((h.small _).isometry (reflect_isometry i y))

def Exterior (f : Space → ℝ) : Prop := ∃ C R : ℝ, ∀ t, R ≤ ‖t‖ → |f t| ≤ C

theorem Exterior.from_center (h : Exterior f) (y : Space) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ z, dist z y = R → |f z| ≤ C := by
  obtain ⟨C,D,hD⟩ := h
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop (D + ‖y‖)] with R hR z hz
  apply (hD z _).trans (le_max_right _ _)
  rw [← hz,dist_eq_norm] at hR
  exact le_of_add_le_add_right (hR.trans (norm_sub_le _ _))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
