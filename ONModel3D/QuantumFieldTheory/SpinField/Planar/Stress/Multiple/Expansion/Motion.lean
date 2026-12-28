module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate

/-! Translation of a magnetic word in a small neighborhood of the
origin. The exact identities below are valid before taking limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {n : ℕ}
    {y : Config 2 n} {x : Point 2}

theorem state_flow (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (l : Fin n → Fin 2) (hy : Good y) :
    flow G Δ t (state G Δ l y) = energy Δ n t • state G Δ l (t • y) := by
  have h := flow_vector hc hb ht (hy.word l)
  rw [vector_eq_state] at h
  exact h

theorem state_raised (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Regular t) (i : Fin 3) (l : Fin n → Fin 2) (hy : Good y) :
    raised G Δ ht.radius i (state G Δ l y) = energy Δ n t • P G Δ l (t • y) i := by
  have h := raised_lift hc hb (transverse_bound hc hb) ht i (raw (hy.word l))
  rw [lift_raw, vector_eq_state, shrink_raw, map_smul, P₀, lin_raw] at h
  exact h

def move (y : Config 2 n) (x : Point 2) : Config 2 n := fun k => y k + x

theorem move_zero (y : Config 2 n) : move y 0 = y := by
  ext k
  simp [move]

theorem move_smul (y : Config 2 n) (x : Point 2) (t : ℝ) :
    move (t • y) (t • x) = t • move y x := by
  funext k
  simp only [move, Pi.smul_apply, smul_add]

theorem move_smooth (y : Config 2 n) : ContDiff ℝ ∞ (move y) :=
  contDiff_pi.mpr fun _ => contDiff_const.add contDiff_id

theorem move_good (hy : Good y) : ∀ᶠ x in 𝓝 0, Good (move y x) := by
  have ht := (move_smooth y).continuous.tendsto 0
  rw [move_zero] at ht
  exact ht.eventually hy.eventually

theorem move_step (y : Config 2 n) (x : Point 2) (i : Fin 3) (t : ℝ) :
    move y (x + t • axis i) = step (move y x) i t := by
  funext k
  simp only [move, step, translation, Pi.smul_apply, Pi.add_apply, add_assoc]

theorem move_state (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (h : Good (move y x)) :
    ContDiffAt ℝ ∞ (fun z => state G Δ l (move y z)) x :=
  (state_smooth hc l h).comp x (move_smooth y).contDiffAt

theorem move_deriv (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (h : Good (move y x)) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => state G Δ l (move y (x + t • axis i)))
      (P G Δ l (move y x) i) 0 := by
  simpa only [move_step] using step_state hc l h i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
