module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Boost
public import UniqueCFT.Geometry.Wedge.Translation
import UniqueCFT.Geometry.Pulse.Frame

/-! A normal translation puts each bounded region inside the base wedge.
Modular covariance of physical translations returns its transported lift
to the required region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.LocalEmbedding

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_right_translate {O : Set Point} (hO : Bornology.IsBounded O) :
    ∃ t : ℝ, (fun p : Point => p + (t,0,t)) '' O ⊆ region 0 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hO
  refine ⟨C+1, ?_⟩
  rw [show (0 : Profile) = const 0 from rfl, region_const]
  rintro _ ⟨p,hp,rfl⟩
  have h₁ : |p.1| ≤ C := by simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans (hC p hp)
  have h₂ : |p.2.2| ≤ C := by
    simpa only [Real.norm_eq_abs] using ((norm_snd_le p.2).trans (norm_snd_le p)).trans (hC p hp)
  change 0 < p.1 + (C+1) ∧ 0 < p.2.2 + (C+1)
  exact ⟨by linarith [neg_abs_le p.1], by linarith [neg_abs_le p.2.2]⟩

private theorem translate_mem_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : Set Point → VonNeumannAlgebra F} {T : Translation F} (ht : T.Covariant S)
    (a : Point) (O : Set Point) (X : F →L[ℂ] F) :
    T.act a X ∈ S ((fun p => p + a) '' O) ↔ X ∈ S O := by
  have he : shifted a ((fun p => p + a) '' O) = O := by
    ext p
    simp [shifted]
  rw [← ht, he]

private theorem conj_act {T : Translation H} (B : Motion H) (g : Point → Point)
    (hg : ∀ a, g (-a) = -g a) (hB : ∀ a x, B (T.op a x) = T.op (g a) (B x))
    (a : Point) (Y : H →L[ℂ] H) :
    B.conjStarAlgEquiv (T.act a Y) = T.act (g a) (B.conjStarAlgEquiv Y) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := B.surjective x
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    Translation.act, mul_apply_eq_comp]
  rw [hB a, ← hg a, ← hB (-a), B.symm_apply_apply]

omit [CompleteSpace H] in
private theorem push_act {T : Translation H} (B : Conjugation H) (g : Point → Point)
    (hg : ∀ a, g (-a) = -g a) (hB : ∀ a x, B.act (T.op a x) = T.op (g a) (B.act x))
    (a : Point) (Y : H →L[ℂ] H) :
    B.push (T.act a Y) = T.act (g a) (B.push Y) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := B.act.surjective x
  simp only [Conjugation.push_apply, B.twice, Translation.act, mul_apply_eq_comp]
  rw [hB a, ← hg a, ← hB (-a), B.twice]

private theorem boost_translate_image (r : ℝ) (a : Point) (O : Set Point) :
    boost r '' ((fun p => p + a) '' O) = (fun p => p + boost r a) '' (boost r '' O) := by
  rw [Set.image_image, Set.image_image]
  congr 1
  funext p
  simp [boost, add_div, mul_add]

private theorem reflect_translate_preimage (a : Point) (O : Set Point) :
    reflect ⁻¹' ((fun p => p + a) '' O) = (fun p => p + reflect a) '' (reflect ⁻¹' O) := by
  have hi : Function.Involutive reflect := UniqueCFT.Geometry.Pulse.reflect_twice
  simp_rw [← hi.image_eq_preimage_symm, Set.image_image]
  congr 1
  funext p
  simp [reflect, add_comm]

variable {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H}
    {Tm : Translation E} {Th : Translation H}
    (h : LocalEmbedding N G J) (K : Kinematics N)
    {O : Set Point} {X : E →L[ℂ] E} {Y : H →L[ℂ] H}

private theorem lift_shift (htm : Tm.Covariant N.net.alg) (hth : Th.Covariant G.net.alg)
    (hJ : ∀ t : ℝ, ∀ x, J (Tm.op (t,0,t) x) = Th.op (t,0,t) (J x))
    (ho : IsOpen O) (hO : Bornology.IsBounded O)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    ∃ t : ℝ, let a : Point := (t,0,t)
      let R := (fun p => p + a) '' O
      IsOpen R ∧ R ⊆ region 0 ∧ Tm.act a X ∈ N.net.alg R ∧ Th.act a Y ∈ G.net.alg R ∧
        ∀ x, Th.act a Y (J x) = J (Tm.act a X x) := by
  obtain ⟨t, ht⟩ := exists_right_translate hO
  let a : Point := (t,0,t)
  refine ⟨t, (Homeomorph.addRight a).isOpenMap O ho, ht,
    (translate_mem_iff htm a O X).mpr hx, (translate_mem_iff hth a O Y).mpr hy, ?_⟩
  intro x
  simp only [Translation.act, mul_apply_eq_comp]
  have hneg : -((t,0,t) : Point) = (-t,0,-t) := by simp
  rw [hneg, ← hJ, ha, ← hJ]

include h K

theorem boost_bounded {r : ℝ} (hr : 0 < r)
    (htm : Tm.Covariant N.net.alg) (hth : Th.Covariant G.net.alg)
    (hJ : ∀ t : ℝ, ∀ x, J (Tm.op (t,0,t) x) = Th.op (t,0,t) (J x))
    (hB : ∀ p x, boostAt G.vacuum (G.net.cut 0) r (Th.op p x) =
      Th.op (boost r p) (boostAt G.vacuum (G.net.cut 0) r x))
    (ho : IsOpen O) (hO : Bornology.IsBounded O)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    (boostAt G.vacuum (G.net.cut 0) r).conjStarAlgEquiv Y ∈ G.net.alg (boost r '' O) ∧
      ∀ x, (boostAt G.vacuum (G.net.cut 0) r).conjStarAlgEquiv Y (J x) =
        J ((boostAt N.vacuum (N.net.cut 0) r).conjStarAlgEquiv X x) := by
  let B := boostAt G.vacuum (G.net.cut 0) r
  let D := boostAt N.vacuum (N.net.cut 0) r
  constructor
  · obtain ⟨t, hR, hRW, hXm, hYm, hrel⟩ := lift_shift htm hth hJ ho hO hx hy ha
    let a : Point := (t,0,t)
    have hmoved := (h.boost_local K hr hR hRW hXm hYm hrel).1
    have hg (p : Point) : boost r (-p) = -boost r p := by simp [boost, neg_div]
    rw [conj_act B (boost r) hg hB a Y, boost_translate_image] at hmoved
    exact (translate_mem_iff hth (boost r a) (boost r '' O) (B.conjStarAlgEquiv Y)).mp hmoved
  · intro x
    obtain ⟨z,rfl⟩ := D.surjective x
    have hop (w : E) : B (J w) = J (D w) := ((h.boost_mirror K).1 r w).symm
    change B.conjStarAlgEquiv Y (J (D z)) = J (D.conjStarAlgEquiv X (D z))
    rw [← hop, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, B.symm_apply_apply, ha, hop,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, D.symm_apply_apply]

theorem mirror_bounded
    (htm : Tm.Covariant N.net.alg) (hth : Th.Covariant G.net.alg)
    (hJ : ∀ t : ℝ, ∀ x, J (Tm.op (t,0,t) x) = Th.op (t,0,t) (J x))
    (hB : ∀ p x, (mirror G.base).act (Th.op p x) = Th.op (reflect p) ((mirror G.base).act x))
    (ho : IsOpen O) (hO : Bornology.IsBounded O)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    (mirror G.base).push Y ∈ G.net.alg (reflect ⁻¹' O) ∧
      ∀ x, (mirror G.base).push Y (J x) = J ((mirror N.base).push X x) := by
  constructor
  · obtain ⟨t, hR, hRW, hXm, hYm, hrel⟩ := lift_shift htm hth hJ ho hO hx hy ha
    let a : Point := (t,0,t)
    have hmoved := (h.mirror_local K hR hRW hXm hYm hrel).1
    have hg (p : Point) : reflect (-p) = -reflect p := by simp [reflect]
    rw [push_act (mirror G.base) reflect hg hB a Y, reflect_translate_preimage] at hmoved
    exact (translate_mem_iff hth (reflect a) (reflect ⁻¹' O) ((mirror G.base).push Y)).mp hmoved
  · intro x
    simp only [Conjugation.push_apply]
    rw [(h.boost_mirror K).2, ha, (h.boost_mirror K).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.LocalEmbedding
