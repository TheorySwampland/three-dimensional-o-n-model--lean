module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Contraction

/-! Separated convergence gives continuous translation matrix elements. The uniform contraction on the completion then gives joint strong continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

variable {P : Frame} [f.NeBot] (h : Limit.Joint ν η f v)

theorem continuous_matrix (w u : Side P) :
    Continuous (fun a : Offset P => ⟪(gram h P).vector w,
      translate h a ((gram h P).vector u)⟫_ℂ) := by
  let Y (a : Offset P) := Fin.append (P.mirror.reflect ∘ w.pos) (fun j => u.pos j + a.val)
  have hc : Continuous Y := by
    refine continuous_pi fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Y,Fin.append_left]
      exact continuous_const
    simp only [Y,Fin.append_right]
    exact continuous_const.add continuous_subtypeVal
  simp_rw [translate_vector,(gram h P).inner_vector]
  have hu := Cartesian.continuous h (Fin.append w.label u.label)
    (Fin.append w.color u.color) (S := {Z | Function.Injective Z}) fun _ hz => hz
  exact Complex.continuous_ofReal.comp
    (hu.comp_continuous hc fun a => distinct w (shift u a))

omit [f.NeBot] in
theorem continuous_adjointOffset : Continuous (adj (P := P)) :=
  ((P.mirror.reflect.continuous.comp continuous_subtypeVal).neg).subtype_mk _

theorem continuous_translated_matrix (u v : Side P) :
    Continuous (fun q : Offset P × Offset P =>
      ⟪translate h q.1 ((gram h P).vector u),translate h q.2 ((gram h P).vector v)⟫_ℂ) := by
  simp_rw [translate_adjoint,← translate_add]
  exact (continuous_matrix h u v).comp
    ((continuous_adjointOffset.comp continuous_fst).add continuous_snd)

theorem continuous_translate_vector (u : Side P) :
    Continuous (fun a => translate h a ((gram h P).vector u)) := by
  let V (a : Offset P) := translate h a ((gram h P).vector u)
  have hc : Continuous (fun q : Offset P × Offset P => (⟪V q.1,V q.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_translated_matrix h u u)
  rw [continuous_iff_continuousAt]
  intro b
  have hsq : Continuous (fun a => ‖V a - V b‖ ^ 2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (((hc.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const)))).add continuous_const)
  have hs : Continuous (fun a => ‖V a - V b‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hs.tendsto' b 0 (by simp)

theorem continuous_translate_domain (x : (gram h P).domain) :
    Continuous (fun a => translate h a x.val) := by
  refine (gram h P).domain_induction (P := fun y => Continuous (fun a => translate h a y.val))
    ?_ ?_ ?_ x
  · simp only [Submodule.coe_zero,map_zero]
    exact continuous_const
  · intro y z hy hz
    simp only [Submodule.coe_add,map_add]
    exact hy.add hz
  · intro c u
    simp only [Submodule.coe_smul_of_tower,map_smul,(gram h P).ket_val]
    exact (continuous_translate_vector h u).const_smul c

theorem continuous_translate_joint :
    Continuous (fun q : (gram h P).Space × Offset P => translate h q.2 q.1) := by
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 (gram h P).dense_domain
    (fun x hx => continuous_translate_domain h ⟨x,hx⟩) ?_
  intro a
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
  exact translate_contraction h a _

theorem continuous_translate (x : (gram h P).Space) :
    Continuous (fun a => translate h a x) := by
  have hc : Continuous (fun a : Offset P => (x,a)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (continuous_translate_joint h).comp hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
