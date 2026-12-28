module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Local

/-!
# From bounded pulses to algebraic cyclicity

The closed complex vacuum orbit is stable under the algebra. Each
differentiated pulse therefore preserves this orbit on the common
field domain, without uniform operator-norm estimates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Submodule UniqueCFT.Modular Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)} {M : VonNeumannAlgebra E}
    {n : ℕ} {D : Set (Point 2)} {a : Point 2} {u : E}

def orbit (M : VonNeumannAlgebra E) (u : E) : Submodule ℂ E where
  carrier := Set.range (fun A : M => A.val u)
  zero_mem' := ⟨⟨0, zero_mem M⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨⟨A.val + B.val, add_mem A.property B.property⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,rfl⟩
    exact ⟨⟨c • A.val, M.toStarSubalgebra.smul_mem A.property c⟩, rfl⟩

theorem apply_mem {Q : E →L[ℂ] E} (hq : Q ∈ M) {x : E}
    (hx : x ∈ (orbit M u).topologicalClosure) : Q x ∈ (orbit M u).topologicalClosure := by
  refine closure_minimal ?_ ((orbit M u).isClosed_topologicalClosure.preimage Q.continuous) hx
  rintro _ ⟨A,rfl⟩
  exact (orbit M u).le_topologicalClosure ⟨⟨Q * A.val, mul_mem hq A.property⟩, rfl⟩

theorem act_mem (hp : Pulses J M D) (i : Fin 2) {f : RealTest} (hf : Inside D f)
    {ξ : J.domain} (hξ : ξ.val ∈ (orbit M u).topologicalClosure) :
    (field J i f ξ).val ∈ (orbit M u).topologicalClosure := by
  obtain ⟨A, ha, hd⟩ := hp i f hf
  let L := (orbit M u).topologicalClosure
  have hm (t) : A t ξ.val ∈ L := apply_mem (ha t).1 hξ
  exact (orbit M u).isClosed_topologicalClosure.mem_of_tendsto (hd ξ).tendsto_slope_zero
    (Eventually.of_forall fun t => L.smul_of_tower_mem t⁻¹ (L.sub_mem (hm _) (hm _)))

theorem product_mem_orbit (hp : Pulses J M D) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (hf : ∀ i, Inside D (f i)) :
    (product J l f).val ∈ (orbit M J.vacuum.val).topologicalClosure := by
  induction n with
  | zero =>
    simp only [product, JointField.word, List.ofFn_zero, List.map_nil, List.prod_nil,
      one_apply_eq_self]
    exact (orbit M _).le_topologicalClosure ⟨⟨1, one_mem M⟩, rfl⟩
  | succ n ih =>
    rw [product_cons]
    exact act_mem hp _ (hf 0) (ih (l ∘ Fin.succ) (f ∘ Fin.succ) fun i => hf _)

theorem cyclic (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i)
    (hw : J.Represents W) (hW : IsWightmanMultiplet W)
    (hp : Pulses J M D) (hd : D ∈ 𝓝 a) : Cyclic M J.vacuum.val := by
  change Dense (orbit M J.vacuum.val : Set E)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  apply vector_zero hr had hw hW hd x
  intro m l f hf
  exact (mem_orthogonal' _ _).mp hx _ (product_mem_orbit hp l f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh
end
