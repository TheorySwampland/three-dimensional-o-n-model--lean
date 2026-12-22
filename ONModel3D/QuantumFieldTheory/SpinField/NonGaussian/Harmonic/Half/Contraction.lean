module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Action

/-! Apply the critical half-space contraction argument to the dense domain of point words and extend the translations to the common completion. -/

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

theorem action_ket_bound (w : Side P) : ∃ C : ℝ, ∀ a : Offset P,
    ‖action h a ((gram h P).ket w)‖ ≤ C := by
  obtain ⟨C,hC⟩ := bounded h w w
  refine ⟨Real.sqrt C,fun a => Real.le_sqrt_of_sq_le ?_⟩
  rw [action_sq,action_ket]
  let b := adj a + a
  change (⟪(gram h P).vector w,(gram h P).vector (shift w b)⟫_ℂ).re ≤ C
  rw [(gram h P).inner_vector]
  exact (Complex.re_le_norm _).trans (hC b)

theorem action_bounded (x : (gram h P).domain) : ∃ C : ℝ, ∀ a : Offset P, ‖action h a x‖ ≤ C := by
  refine (gram h P).domain_induction (P := fun y => ∃ C : ℝ, ∀ a, ‖action h a y‖ ≤ C) ?_ ?_ ?_ x
  · exact ⟨0,by simp⟩
  · rintro v w ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C + D,fun a => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC a) (hD a))
  · intro c u
    obtain ⟨C,hC⟩ := action_ket_bound h u
    refine ⟨‖c‖ * C,fun a => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC a) (norm_nonneg _)

theorem action_contraction (a : Offset P) (x : (gram h P).domain) : ‖action h a x‖ ≤ ‖x‖ := by
  let g (b : Offset P) := ‖action h b x‖
  have hb : BddAbove (Set.range g) := by
    obtain ⟨C,hC⟩ := action_bounded h x
    exact ⟨C,Set.forall_mem_range.mpr hC⟩
  have hsup : iSup g ≤ (‖x‖ + iSup g) / 2 := by
    apply ciSup_le
    intro b
    let c := adj b + b
    have he : g b ^ 2 ≤ ‖x‖ * g c :=
      (action_sq h b x).le.trans (re_inner_le_norm (𝕜 := ℂ) x (action h c x))
    have hi := le_ciSup hb c
    have hp : 0 ≤ g c := norm_nonneg _
    nlinarith [sq_nonneg (‖x‖ - g c), norm_nonneg x]
  exact (le_ciSup hb a).trans (by linarith)

def translate (a : Offset P) : (gram h P).Space →L[ℂ] (gram h P).Space :=
  let T := ((gram h P).domain.subtype.comp (action h a)).mkContinuous 1
    (fun x => by rw [one_mul]; exact action_contraction h a x)
  T.extend (gram h P).domain.subtypeL

theorem translate_domain (a : Offset P) (x : (gram h P).domain) :
    translate h a x.val = (action h a x).val := by
  unfold translate
  exact ContinuousLinearMap.extend_eq _ (e := (gram h P).domain.subtypeL)
    (gram h P).dense_domain.denseRange_subtypeVal isometry_subtypeVal.isUniformInducing x

theorem translate_vector (a : Offset P) (u : Side P) :
    translate h a ((gram h P).vector u) = (gram h P).vector (shift u a) := by
  rw [← (gram h P).ket_val u,translate_domain,action_ket,(gram h P).ket_val]

theorem translate_contraction (a : Offset P) (x : (gram h P).Space) :
    ‖translate h a x‖ ≤ ‖x‖ := by
  refine (gram h P).dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => ‖translate h a y‖ ≤ ‖y‖) x
      (isClosed_le (translate h a).continuous.norm continuous_norm) ?_
  intro y
  rw [translate_domain]
  exact action_contraction h a y

theorem translate_norm_le (a : Offset P) : ‖translate h a‖ ≤ 1 :=
  (translate h a).opNorm_le_bound zero_le_one fun x => by
    simpa using translate_contraction h a x

theorem translate_zero (x : (gram h P).Space) : translate h 0 x = x := by
  refine (gram h P).dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => translate h 0 y = y) x
      (isClosed_eq (translate h 0).continuous continuous_id) ?_
  intro y
  rw [translate_domain,action_zero]
  rfl

theorem translate_add (a b : Offset P) (x : (gram h P).Space) :
    translate h (a+b) x = translate h a (translate h b x) := by
  refine (gram h P).dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => translate h (a+b) y = translate h a (translate h b y)) x
      (isClosed_eq (translate h (a+b)).continuous
        ((translate h a).continuous.comp (translate h b).continuous)) ?_
  intro y
  rw [translate_domain,translate_domain,translate_domain,action_add,mul_apply_eq_comp]

theorem translate_adjoint (a : Offset P) (x y : (gram h P).Space) :
    ⟪translate h a x,y⟫_ℂ = ⟪x,translate h (adj a) y⟫_ℂ := by
  have hd := (gram h P).dense_domain.denseRange_subtypeVal
  refine (hd.prodMap hd).induction_on (p := fun z =>
    ⟪translate h a z.1,z.2⟫_ℂ = ⟪z.1,translate h (adj a) z.2⟫_ℂ)
    (x,y) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨u,v⟩
  simp only [Prod.map_apply,translate_domain]
  exact action_adjoint h a u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
