module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfTranslation

/-! Reflection doubling for all admissible translations. The absolute
product bounds are uniform, so one can take the supremum over the whole
bounded orbit in the Cauchy–Schwarz estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ReflectedSpace

open scoped InnerProductSpace

variable {N : ℕ+} {P : Region} {R : Mirror} {M : MomentFamily N} (h : ReflectedSpace M R P)

theorem move_sq (a : offsets R P) (x : h.gram.domain) :
    ‖h.move a x‖ ^ 2 = (⟪x,h.move (h.adjointOffset a + a) x⟫_ℂ).re := by
  rw [h.move_add,mul_apply_eq_comp,← h.move_adjoint]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

theorem move_ket_bound (u : HalfWord N P) : ∃ C : ℝ, ∀ a : offsets R P,
    ‖h.move a (h.gram.ket u)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.bounded _ _ u.labels u.labels (reflect R u.test) u.test
  refine ⟨Real.sqrt C, fun a => Real.le_sqrt_of_sq_le ?_⟩
  rw [h.move_sq,h.move_ket]
  let b := h.adjointOffset a + a
  change (⟪h.gram.vector u,h.gram.vector (u.shift b.val b.property.1)⟫_ℂ).re ≤ C
  rw [h.gram.inner_vector]
  change (innerWord M R u _).re ≤ C
  rw [innerWord_shift]
  exact (Complex.re_le_norm _).trans (hC b.val)

theorem move_bounded (x : h.gram.domain) : ∃ C : ℝ, ∀ a : offsets R P, ‖h.move a x‖ ≤ C := by
  refine h.gram.domain_induction (P := fun y => ∃ C : ℝ, ∀ a, ‖h.move a y‖ ≤ C) ?_ ?_ ?_ x
  · exact ⟨0,by simp⟩
  · rintro v w ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C + D,fun a => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC a) (hD a))
  · intro c u
    obtain ⟨C,hC⟩ := h.move_ket_bound u
    refine ⟨‖c‖ * C,fun a => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC a) (norm_nonneg _)

theorem move_contraction (a : offsets R P) (x : h.gram.domain) : ‖h.move a x‖ ≤ ‖x‖ := by
  let g (b : offsets R P) := ‖h.move b x‖
  have hb : BddAbove (Set.range g) := by
    obtain ⟨C,hC⟩ := h.move_bounded x
    exact ⟨C,Set.forall_mem_range.mpr hC⟩
  have hsup : iSup g ≤ (‖x‖ + iSup g) / 2 := by
    apply ciSup_le
    intro b
    let c := h.adjointOffset b + b
    have he : g b ^ 2 ≤ ‖x‖ * g c :=
      (h.move_sq b x).le.trans (re_inner_le_norm (𝕜 := ℂ) x (h.move c x))
    have hi := le_ciSup hb c
    have hp : 0 ≤ g c := norm_nonneg _
    nlinarith [sq_nonneg (‖x‖ - g c), norm_nonneg x]
  exact (le_ciSup hb a).trans (by linarith)

def translate (a : offsets R P) : h.gram.Space →L[ℂ] h.gram.Space :=
  let T := (h.gram.domain.subtype.comp (h.move a)).mkContinuous 1
    (fun x => by rw [one_mul]; exact h.move_contraction a x)
  T.extend h.gram.domain.subtypeL

theorem translate_domain (a : offsets R P) (x : h.gram.domain) :
    h.translate a x.val = (h.move a x).val := by
  unfold translate
  exact ContinuousLinearMap.extend_eq _ (e := h.gram.domain.subtypeL)
    h.gram.dense_domain.denseRange_subtypeVal isometry_subtypeVal.isUniformInducing x

theorem translate_vector (a : offsets R P) (u : HalfWord N P) :
    h.translate a (h.gram.vector u) = h.gram.vector (u.shift a.val a.property.1) := by
  rw [← h.gram.ket_val u,h.translate_domain,h.move_ket,h.gram.ket_val]

theorem translate_contraction (a : offsets R P) (x : h.gram.Space) :
    ‖h.translate a x‖ ≤ ‖x‖ := by
  refine h.gram.dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => ‖h.translate a y‖ ≤ ‖y‖) x
      (isClosed_le (h.translate a).continuous.norm continuous_norm) ?_
  intro y
  rw [h.translate_domain]
  exact h.move_contraction a y

theorem translate_norm_le (a : offsets R P) : ‖h.translate a‖ ≤ 1 :=
  (h.translate a).opNorm_le_bound zero_le_one fun x => by
    simpa using h.translate_contraction a x

theorem translate_zero (x : h.gram.Space) : h.translate 0 x = x := by
  refine h.gram.dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => h.translate 0 y = y) x
      (isClosed_eq (h.translate 0).continuous continuous_id) ?_
  intro y
  rw [h.translate_domain,h.move_zero]
  rfl

theorem translate_add (a b : offsets R P) (x : h.gram.Space) :
    h.translate (a+b) x = h.translate a (h.translate b x) := by
  refine h.gram.dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => h.translate (a+b) y = h.translate a (h.translate b y)) x
      (isClosed_eq (h.translate (a+b)).continuous
        ((h.translate a).continuous.comp (h.translate b).continuous)) ?_
  intro y
  rw [h.translate_domain,h.translate_domain,h.translate_domain,h.move_add,mul_apply_eq_comp]

theorem translate_adjoint (a : offsets R P) (x y : h.gram.Space) :
    ⟪h.translate a x,y⟫_ℂ = ⟪x,h.translate (h.adjointOffset a) y⟫_ℂ := by
  have hd := h.gram.dense_domain.denseRange_subtypeVal
  refine (hd.prodMap hd).induction_on (p := fun z =>
    ⟪h.translate a z.1,z.2⟫_ℂ = ⟪z.1,h.translate (h.adjointOffset a) z.2⟫_ℂ)
    (x,y) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨u,v⟩
  simp only [Prod.map_apply,h.translate_domain]
  exact h.move_adjoint a u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ReflectedSpace
end
