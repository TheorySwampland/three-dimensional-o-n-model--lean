module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Implement

/-! # Recovering each local conjugate from a distant cyclic square -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Filter
open UniqueCFT.Entropy.PulseWord.Algebra (join join_le anti)
open UniqueCFT.Geometry.Wedge (mem_conjugate conjugate_le)
open Lower.Contact (openSquare openSquare_open)
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Ultrafilter ι} {ξ : ι → H} {u : ι → Motion H}
    {A B C E : H →L[ℂ] H} [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {r : ι → ℝ}

private theorem products (hab : Carries V ξ u A B) (hec : Carries V ξ u⁻¹ E C)
    (hu : ∀ i, u i (ξ i) = ξ i) (he : E*B = B*E)
    (hcomm : ∀ᶠ i in V, E * (u i).conjStarAlgEquiv A = (u i).conjStarAlgEquiv A * E) :
    Carries V ξ u (A*C) (B*E) := by
  unfold Carries Tracks at hab hec ⊢
  have hh := (hec.const_mul ‖A‖).add (hab.const_mul ‖E‖)
  rw [mul_zero,mul_zero,add_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hcomm] with i hi
  have hmid : u i (A ((u i).symm (E (ξ i)))) = E (u i (A (ξ i))) := by
    have e := DFunLike.congr_fun hi (ξ i)
    simp only [mul_apply_eq_comp,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] at e
    rw [show (u i).symm (ξ i) = ξ i from
      (u i).symm_apply_eq.mpr (hu i).symm] at e
    exact e.symm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (E (u i (A (ξ i)))) _).trans
    (add_le_add ?_ ?_)
  · rw [← hmid,mul_apply_eq_comp,← map_sub,(u i).norm_map,← map_sub]
    refine (A.le_opNorm _).trans ?_
    rw [norm_sub_rev]
    exact le_rfl
  · rw [← he,mul_apply_eq_comp,← map_sub]
    exact E.le_opNorm _

private theorem commutes (h : Ambient Ω M)
    (hr : Tendsto r V atTop) (hi : ∀ i, Inside M D (r i) (u i))
    (s : Test M) {F : Set ℂ} (ho : IsOpen F) (hf : Bornology.IsBounded F)
    (hd : Disjoint s.window F) (he : E ∈ M F) :
    ∀ᶠ i in V, E * (u i).conjStarAlgEquiv s.op = (u i).conjStarAlgEquiv s.op * E := by
  filter_upwards [hr.eventually (eventually_square s.bounded.isCompact_closure.isBounded),
    hr.eventually (eventually_square hf)] with i hs hF
  have hj : join (M s.window) (remote M D (r i)) ≤ (M F).commutant :=
    join_le.mpr ⟨h.localize ho hd,fun _ hmem => anti (h.generated.mono hF) hmem.2⟩
  have ht : (u i).conjStarAlgEquiv s.op ∈
      conjugate (u i) (M (openSquare s.z s.a)) := by
    apply mem_conjugate.mpr
    rw [StarAlgEquiv.symm_apply_apply]
    exact s.mem
  exact VonNeumannAlgebra.mem_commutant_iff.mp
    (hj (hi i s.z s.a s.b s.pos s.margin hs ht)) E he

/-- Commutation with one fixed, separated test square determines the
action of the limiting conjugate on an entire dense vacuum orbit. -/
theorem preserves_tests (h : Ambient Ω M) (c : Condition Ω M V ξ)
    (hp : Models V ξ u M) (hn : Models V ξ u⁻¹ M)
    (hu : ∀ i, u i (ξ i) = ξ i) (hr : Tendsto r V atTop)
    (hi : ∀ i, Inside M D (r i) (u i))
    (v : Motion H)
    (hv : ∀ {X Y : H →L[ℂ] H}, Local M X → Local M Y →
      Carries V ξ u X Y → v (X Ω) = Y Ω)
    (s : Test M) : v.conjStarAlgEquiv s.op ∈ M s.window := by
  obtain ⟨B,hB,hAB⟩ := hp.carry h c s
  have hB' : Local M B := ⟨_,s.isOpen,s.bounded,hB⟩
  obtain ⟨_,hr',z,hz⟩ := remote_square s.bounded
  let F := openSquare z 2
  have ho : IsOpen F := openSquare_open _ _
  have hf : Bornology.IsBounded F := square_bounded _ _
  have hd : Disjoint s.window F := hz.symm.mono_left (subset_closure.trans hr')
  have heq : v.conjStarAlgEquiv s.op = B := by
    have hc := h.cyclic F ho (square_nonempty _ zero_lt_two)
    apply DFunLike.coe_injective
    apply DenseRange.equalizer hc (v.conjStarAlgEquiv s.op).continuous B.continuous
    funext a
    let E := a.val
    have he : E ∈ M F := a.property
    have hE : Local M E := ⟨_,ho,hf,he⟩
    obtain ⟨C,hC,hEC⟩ := hn.lift h c hE
    have hCE := hEC.inv
    rw [inv_inv] at hCE
    have hmul := products hAB hEC hu
      (VonNeumannAlgebra.mem_commutant_iff.mp (h.localize ho hd hB) E he)
      (commutes h hr hi s ho hf hd he)
    change v.conjStarAlgEquiv s.op (E Ω) = B (E Ω)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show v.symm (E Ω) = C Ω from v.symm_apply_eq.mpr (hv hC hE hCE).symm]
    exact hv (s.localOp.mul hC h.generated) (hB'.mul hE h.generated) hmul
  rwa [heq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
