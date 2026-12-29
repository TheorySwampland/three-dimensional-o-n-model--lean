module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed.Differential

/-! For a fixed exterior word one may translate before reducing
the radius. Its reflected points remain exterior for a neighborhood
of zero depending only on that word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress Stress.Insertion.Radial
open Stress.Insertion.Radial.Compressed
open scoped RealInnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ}
  {x : Config 2 n} {w : Word} {u : Point 2}

theorem near_word (w : Word) : ∀ᶠ u in 𝓝 (0 : Point 2), Good (inverseShift w u) :=
  (inverseShift_differentiable w).continuousAt.eventually
    ((good_open _).eventually_mem (by rw [inverseShift_zero]; exact w.good))

theorem word_pair (hc : G.IsConformal (fun _ => Δ)) (hw : Good (inverseShift w u))
    (l : Fin n → Fin 2) (hx : Good x) (hy : Good (fun i => x i + u)) :
    ⟪vector G Δ w,state G Δ l (fun i => x i + u)⟫ =
    ⟪act G Δ w (1,u),state G Δ l x⟫ := by
  let v := hw.word w.label
  have he : (fun i => Fin.append v.outer x i + u) =
      Fin.append w.outer (fun i => x i + u) := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      erw [Fin.append_left,Fin.append_left]
      change inversion (inversion (w.outer i - u)) + u = w.outer i
      rw [inv_twice,sub_add_cancel]
    | right i => erw [Fin.append_right,Fin.append_right]
  have ht := shift_spin hc (Fin.append w.label l) (v.joint_distinct (hx.word l)) u
  change spin G _ _ (fun i => Fin.append v.outer x i + u) =
    spin G _ _ (Fin.append v.outer x) at ht
  rw [he] at ht
  have hs : size Δ (inverseShift w u) = v.scale Δ := rfl
  rw [Compressed.act,Compressed.weight]
  dsimp only
  rw [energy_one,one_mul,one_smul,hs,real_inner_smul_left,state,dite_eq_left hy,
    state,dite_eq_left hw,state,dite_eq_left hx,inner_vector hc,inner_vector hc]
  change (w.scale Δ)⁻¹ * spin G _ (Fin.append w.label l)
      (Fin.append w.outer (fun i => x i + u)) =
    v.scale Δ / w.scale Δ * ((v.scale Δ)⁻¹ * spin G _ (Fin.append w.label l) (Fin.append v.outer x))
  erw [ht,div_eq_inv_mul,mul_assoc,← mul_assoc (v.scale Δ),
    mul_inv_cancel₀ (v.scale_pos Δ).ne',one_mul]
  rfl

theorem word_deriv (hc : G.IsConformal (fun _ => Δ)) (w : Word) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => act G Δ w (1,t • axis i)) (Word.K G Δ i w) 0 := by
  simp_rw [act_axis]
  exact twist_state hc w.label w.good i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
