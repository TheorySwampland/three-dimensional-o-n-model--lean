module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Invariance of the weak primary conditions under the full coordinate
rotation group and its infinitesimal generators. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

variable {n : ℕ} {z : Config 2 n} {Q : Tensor}

theorem Lowest.translated (h : Lowest x) (l : Fin n → Fin 2) (hz : Good z) (v : Point 2) :
    ⟪x,fderiv ℝ (state G Δ l) z (fun _ => v)⟫_ℝ = 0 := by
  have he : (fun _ : Fin n => v) = ∑ i, v i • translation n i := by
    funext a b
    simp [Finset.sum_apply,translation,axis,Pi.single_apply]
  have h₀ (i : Fin 3) : ⟪x,fderiv ℝ (state G Δ l) z (translation n i)⟫_ℝ = 0 := by
    have he' := h i (raw (hz.word l))
    rw [P₀,lin_raw] at he'
    exact he'
  rw [he,map_sum,inner_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul,real_inner_smul_right,h₀,mul_zero]

theorem spatial_translate (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1)
    (l : Fin n → Fin 2) (hz : Good z) (i : Fin 3) :
    spatial G Δ Q (P G Δ l z i) =
      fderiv ℝ (state G Δ l) (Q.mulVec ∘ z) (fun _ => Q.mulVec (axis i)) := by
  have hd := (spatial G Δ Q).hasFDerivAt.comp_hasDerivAt 0 (step_state hc l hz i)
  have hd' := through (state_deriv hc l (hz.spatial hQ)).differentiableAt
    (fun _ => Q.mulVec (axis i))

  have ht : Tendsto (step z i) (𝓝 0) (𝓝 z) := by
    simpa using (step_deriv z i).continuousAt.tendsto
  refine hd.unique (hd'.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hz.eventually] with t hu
  dsimp only [Function.comp_apply]
  rw [spatial_state hc hQ l hu]
  congr 1
  funext a
  simp only [step,translation,Pi.add_apply,Pi.smul_apply,Function.comp_apply,
    Matrix.mulVec_add,Matrix.mulVec_smul]

theorem Lowest.turn (h : Lowest x) (hc : G.IsConformal (fun _ => Δ))
    (hij : i ≠ j) (θ : ℝ) : Lowest (Radial.turn G Δ i j θ x) := by
  have he (k : Fin 3) (a : Word) :
      ⟪Radial.turn G Δ i j θ x,Word.P G Δ k a⟫_ℝ = 0 := by
    rw [turn_adjoint hc hij,Radial.turn,Word.P,
      spatial_translate hc (plane_orthogonal hij (-θ)) a.label a.good]
    exact h.translated _ (a.good.spatial (plane_orthogonal hij (-θ))) _
  intro k f
  rw [P₀,lin_combine]
  simp only [combine,inner_sum,real_inner_smul_right,he,mul_zero,Finset.sum_const_zero]

theorem primary_turn (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hij : i ≠ j) (θ : ℝ) (hx : x ∈ Primary G Δ d) :
    turn G Δ i j θ x ∈ Primary G Δ d :=
  ⟨(primary_mem.mp hx).1.turn hc hb hij θ,(primary_mem.mp hx).2.turn hc hij θ⟩

theorem primary_velocity (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hij : i ≠ j) (hx : x ∈ Primary G Δ d) :
    angularVelocity G Δ i j x ∈ Primary G Δ d := by
  obtain ⟨he,h⟩ := primary_mem.mp hx
  refine ⟨he.velocity hc hb hij,fun k f => ?_⟩
  have hd := (velocity_deriv hc hb (transverse_bound hc hb) hij he.band).inner ℝ
    (hasDerivAt_const (0:ℝ) (P₀ G Δ k f))
  rw [inner_zero_right,zero_add] at hd
  exact hd.unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => h.turn hc hij θ k f))

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
