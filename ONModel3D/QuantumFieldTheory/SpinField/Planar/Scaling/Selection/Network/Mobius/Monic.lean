module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Value

/-! Products of fields at a listed sequence of points. The value of such a
product is the correlation function in the listed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation MvPolynomial
open Critical.Interaction (Kernel)

namespace Table

variable {V : Set (Point 2)} {n m : ℕ}

/-- One product of fields, in a fixed order. -/
def monic (i : Fin n → Fin 2) (x : Config 2 n) : Table := ∏ k, X (i k,x k)

theorem monic_word (i : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    ∃ (s : Finset (Fin 2 × Point 2)) (e : Fin n ≃ s), monic i x = word s ∧
      Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2)) ∧ (∀ k, (e k).val = (i k,x k)) := by
  classical
  let f : Fin n → Fin 2 × Point 2 := fun k => (i k,x k)
  have hf : Function.Injective f := fun a b h => hx (Prod.ext_iff.mp h).2
  let s := Finset.univ.image f
  let e : Fin n ≃ s := Equiv.ofBijective
    (fun k => ⟨f k,Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h),fun ⟨v,hv⟩ => by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨k,rfl⟩⟩
  refine ⟨s,e,(Finset.prod_image hf.injOn).symm,?_,fun _ => rfl⟩
  intro v hv w hw h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
  have h' : x a = x b := h
  rw [hx h']

theorem value_monic {K : Kernel 2} (hK : Symmetric K) (i : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) : value K (monic i x) = K n i x := by
  obtain ⟨s,e,hs,hi,he⟩ := monic_word i hx
  rw [hs,value_word,← entry_eq hK hi e]
  simp only [he]

theorem clean_monic (i : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x)
    (hV : ∀ k, x k ∈ V) : monic i x ∈ Clean V := by
  obtain ⟨s,e,hs,hi,he⟩ := monic_word i hx
  rw [hs]
  refine clean_word (fun v hv => ?_) hi
  obtain ⟨k,hk⟩ := e.surjective ⟨v,hv⟩
  have h := he k
  rw [hk] at h
  change v = _ at h
  rw [h]
  exact hV k

theorem monic_append (i : Fin n → Fin 2) (j : Fin m → Fin 2) (x : Config 2 n) (y : Config 2 m) :
    monic (Fin.append i j) (Fin.append x y) = monic i x * monic j y := by
  rw [monic,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem push_monic (f : Point 2 → Point 2) (u : Point 2 → ℝ) (i : Fin n → Fin 2)
    (x : Config 2 n) : push f u (monic i x) = (∏ k, u (x k)) • monic i (f ∘ x) := by
  rw [monic,map_prod,monic,smul_eq_C_mul,map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => push_X f u _

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
