module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Leg

/-!
# Intrinsic one-leg Hilbert space

Take the closed complex span of the actual local vacuum legs. Real
separation is inherited from the ambient algebra, and cyclicity
holds by the choice of Hilbert space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Complex ClosedSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D : Set (Point 2)}

def localTests (D : Set (Point 2)) : Submodule ℝ RealTest where
  carrier := {f | Inside D f}
  zero_mem' := ⟨HasCompactSupport.zero, by simp⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1,
    (tsupport_add ⇑f ⇑g).trans (Set.union_subset hf.2 hg.2)⟩
  smul_mem' := fun c f hf => ⟨hf.1.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) ⇑f).trans hf.2⟩

def legLinear (J : JointField 2 E (Fin 2)) : RealTest →ₗ[ℝ] E where
  toFun := leg J 0
  map_add' f g := by
    unfold leg field
    rw [map_add, map_add]
    rfl
  map_smul' c f := by
    unfold leg field
    rw [map_smul, ← Complex.coe_smul, map_smul]
    exact Complex.coe_smul c (J.act 0 (JointField.complexify f) J.vacuum).val

def single (J : JointField 2 E (Fin 2)) (D : Set (Point 2)) : ClosedSubmodule ℂ E :=
  ⟨(Submodule.span ℂ (windows (leg J 0) D)).topologicalClosure, isClosed_closure⟩

variable [CompleteSpace E] {M : VonNeumannAlgebra E}

private theorem total (K : ClosedSubmodule ℝ (single J D))
    (h : ∀ f, Inside D f → (single J D).toSubmodule.orthogonalProjectionOnto (leg J 0 f) ∈ K) :
    K ⊔ K.mulI = ⊤ := by
  let T := K ⊔ K.mulI
  have hi : T.mulI = T := by rw [show T = K ⊔ K.mulI from rfl, mulI_sup, mulI_mulI_eq, sup_comm]
  have hs (z : single J D) (hz : z ∈ T) (c : ℂ) : c • z ∈ T := by
    have him : I • z ∈ T := hi ▸ mulI_mem hz
    rw [← re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    exact T.add_mem (T.smul_mem _ hz) (T.smul_mem _ him)
  let P := (single J D).toSubmodule.orthogonalProjectionOnto
  have hm : ∀ x ∈ single J D, P x ∈ T := by
    intro x hx
    refine closure_minimal ?_ (T.isClosed.preimage P.continuous) hx
    intro y hy
    change y ∈ Submodule.span ℂ (windows (leg J 0) D) at hy
    change P y ∈ T
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      exact (show K ≤ T from le_sup_left) (h f hf)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact hs _ ha c
  apply top_unique
  intro z _
  have ht := hm z z.property
  rw [show P z.val = z from Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z] at ht
  exact ht

theorem single_sector (hp : Pulses J M D) (hM' : Cyclic M.commutant J.vacuum.val) :
    Nonempty (Sector J D (single J D)) := by
  let H := (single J D).toSubmodule
  let P := H.orthogonalProjectionOnto
  let V := H.subtypeₗᵢ
  let b := (P.restrictScalars ℝ).toLinearMap.comp (legLinear J)
  let K : ClosedSubmodule ℝ (single J D) :=
    ⟨((localTests D).map b).topologicalClosure, isClosed_closure⟩
  have hfull : closure (windows b D) = (K : Set (single J D)) := by
    change closure (windows b D) = closure ((localTests D).map b : Set H)
    apply congrArg closure
    ext x
    exact ⟨fun ⟨f,hf,he⟩ => ⟨f,hf,he⟩, fun ⟨f,hf,he⟩ => ⟨f,hf,he⟩⟩
  have ha (f : RealTest) (hf : Inside D f) : V (b f) = leg J 0 f := by
    have h : leg J 0 f ∈ H :=
      subset_closure (Submodule.subset_span (show leg J 0 f ∈ windows (leg J 0) D from ⟨f,hf,rfl⟩))
    exact Submodule.starProjection_eq_self_iff.mpr h
  have hmap (z) (hz : z ∈ K) : V z ∈ localSpace M J.vacuum.val := by
    refine closure_minimal ?_ ((localSpace M J.vacuum.val).isClosed.preimage V.continuous)
      (show z ∈ closure (windows b D) from hfull.symm ▸ hz)
    rintro _ ⟨f,hf,rfl⟩
    change V (b f) ∈ localSpace M J.vacuum.val
    rw [ha f hf]
    exact hp.leg_mem 0 hf
  have hsep : K ⊓ K.mulI = ⊥ := by
    apply bot_unique
    intro z hz
    obtain ⟨x, hx, he⟩ := mem_mulI_iff.mp hz.2
    have hi : V z ∈ (localSpace M J.vacuum.val) ⊓ (localSpace M J.vacuum.val).mulI := by
      refine ⟨hmap _ hz.1, ?_⟩
      rw [he, map_smul]
      exact mulI_mem (hmap _ hx)
    rw [space_separating hM', mem_bot] at hi
    exact mem_bot.mpr (V.injective (hi.trans (map_zero V).symm))
  have hcyc : K ⊔ K.mulI = ⊤ := total K fun f hf =>
    show b f ∈ (K : Set (single J D)) from hfull ▸
      (subset_closure (show b f ∈ windows b D from ⟨f,hf,rfl⟩))
  exact ⟨⟨⟨K, hsep, hcyc⟩, b, V, ha, hfull⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
