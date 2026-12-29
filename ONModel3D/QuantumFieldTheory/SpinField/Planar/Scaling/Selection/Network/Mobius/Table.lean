module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Span.Basic

/-! Tables of products of coordinate fields at points. The product of two
tables at separate points and the action of a weighted map of points
are the operations of the polynomial algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation MvPolynomial

/-- Finite real combinations of products of coordinate fields at points. -/
abbrev Table := MvPolynomial (Fin 2 × Point 2) ℝ

namespace Table

variable {U V : Set (Point 2)} {S T : Table}

def word (s : Finset (Fin 2 × Point 2)) : Table := ∏ v ∈ s, X v

/-- Combinations of products at distinct points of a fixed set. -/
def Clean (U : Set (Point 2)) : Submodule ℝ Table :=
  Submodule.span ℝ {T | ∃ s : Finset (Fin 2 × Point 2),
    (∀ v ∈ s, v.2 ∈ U) ∧ Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2)) ∧ T = word s}

theorem clean_word {s : Finset (Fin 2 × Point 2)} (hs : ∀ v ∈ s, v.2 ∈ U)
    (hi : Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2))) : word s ∈ Clean U :=
  Submodule.subset_span ⟨s,hs,hi,rfl⟩

theorem clean_mono (h : U ⊆ V) : Clean U ≤ Clean V :=
  Submodule.span_mono fun _ ⟨s,hs,hi,he⟩ => ⟨s,fun v hv => h (hs v hv),hi,he⟩

theorem clean_one : (1 : Table) ∈ Clean U := by
  have h : word ∅ ∈ Clean U := clean_word (by simp) (by simp)
  simpa only [word,Finset.prod_empty] using h

/-- Two linear statements agree on clean tables when they agree on words. -/
theorem clean_induction {p : Table → Prop} (hT : T ∈ Clean U)
    (word : ∀ s : Finset (Fin 2 × Point 2), (∀ v ∈ s, v.2 ∈ U) →
      Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2)) → p (word s))
    (zero : p 0) (add : ∀ S T, p S → p T → p (S+T)) (smul : ∀ (a : ℝ) T, p T → p (a • T)) :
    p T := by
  refine Submodule.span_induction ?_ zero (fun S T _ _ => add S T) (fun a T _ => smul a T) hT
  rintro _ ⟨s,hs,hi,rfl⟩
  exact word s hs hi

theorem clean_mul (hS : S ∈ Clean U) (hT : T ∈ Clean V) (hd : Disjoint U V) :
    S * T ∈ Clean (U ∪ V) := by
  classical
  refine clean_induction (p := fun S => S * T ∈ Clean (U ∪ V)) hS (fun s hs hi => ?_) (by rw [zero_mul]; exact zero_mem _)
    (fun _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
    (fun a _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h)
  refine clean_induction (p := fun T => word s * T ∈ Clean (U ∪ V)) hT (fun t ht hj => ?_) (by rw [mul_zero]; exact zero_mem _)
    (fun _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
    (fun a _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ a h)
  have hst : Disjoint s t := Finset.disjoint_left.mpr fun v hv hw =>
    Set.disjoint_left.mp hd (hs v hv) (ht v hw)
  have he : word s * word t = word (s ∪ t) := (Finset.prod_union hst).symm
  rw [he]
  refine clean_word (fun v hv => ?_) ?_
  · exact (Finset.mem_union.mp hv).imp (hs v) (ht v)
  rw [Finset.coe_union,Set.injOn_union (Finset.disjoint_coe.mpr hst)]
  refine ⟨hi,hj,fun v hv w hw h => ?_⟩
  exact Set.disjoint_left.mp hd (hs v hv) (h ▸ ht w hw)

/-- Move every field and multiply it by a function of its position. -/
def push (f : Point 2 → Point 2) (u : Point 2 → ℝ) : Table →ₐ[ℝ] Table :=
  aeval fun v => C (u v.2) * X (v.1,f v.2)

theorem push_X (f : Point 2 → Point 2) (u : Point 2 → ℝ) (v : Fin 2 × Point 2) :
    push f u (X v) = C (u v.2) * X (v.1,f v.2) := aeval_X _ v

theorem push_word {f : Point 2 → Point 2} (u : Point 2 → ℝ) (hf : Set.InjOn f U)
    {s : Finset (Fin 2 × Point 2)} (hs : ∀ v ∈ s, v.2 ∈ U) :
    push f u (word s) = (∏ v ∈ s, u v.2) • word (s.image (Prod.map id f)) := by
  classical
  have hi : Set.InjOn (Prod.map id f : Fin 2 × Point 2 → Fin 2 × Point 2) s := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
    have h₁ : i = j := congrArg Prod.fst h
    have h₂ : x = y := hf (hs _ hx) (hs _ hy) (congrArg Prod.snd h)
    rw [h₁,h₂]
  rw [word,map_prod,word,Finset.prod_image hi,smul_eq_C_mul,map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => push_X f u v

theorem clean_push {f : Point 2 → Point 2} (u : Point 2 → ℝ) (hf : Set.InjOn f U)
    (hT : T ∈ Clean U) : push f u T ∈ Clean (f '' U) := by
  classical
  refine clean_induction (p := fun T => push f u T ∈ Clean (f '' U)) hT (fun s hs hi => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
    (fun a _ h => by rw [map_smul]; exact Submodule.smul_mem _ a h)
  rw [push_word u hf hs]
  refine Submodule.smul_mem _ _ (clean_word (fun v hv => ?_) ?_)
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨w.2,hs w hw,rfl⟩
  · rintro _ hv' _ hw' h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv')
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw')
    exact congrArg _ (hi hv hw (hf (hs v hv) (hs w hw) h))

/-- The action only sees the values at the points of the table. -/
theorem push_congr {f g : Point 2 → Point 2} {u v : Point 2 → ℝ} (hT : T ∈ Clean U)
    (hf : Set.EqOn f g U) (hu : Set.EqOn u v U) : push f u T = push g v T := by
  refine clean_induction (p := fun T => push f u T = push g v T) hT (fun s hs _ => ?_) (by rw [map_zero,map_zero])
    (fun _ _ h₁ h₂ => by rw [map_add,map_add,h₁,h₂]) (fun a _ h => by rw [map_smul,map_smul,h])
  rw [word,map_prod,map_prod]
  exact Finset.prod_congr rfl fun w hw => by rw [push_X,push_X,hf (hs w hw),hu (hs w hw)]

theorem push_push (f g : Point 2 → Point 2) (u v : Point 2 → ℝ) (T : Table) :
    push g v (push f u T) = push (g ∘ f) (fun x => u x * v (f x)) T := by
  refine DFunLike.congr_fun (f := (push g v).comp (push f u)) (algHom_ext fun w => ?_) T
  rw [AlgHom.comp_apply,push_X,push_X,map_mul,push_X,algHom_C,← mul_assoc,C_mul]
  rfl

theorem push_id (hT : T ∈ Clean U) {f : Point 2 → Point 2} {u : Point 2 → ℝ}
    (hf : Set.EqOn f id U) (hu : ∀ x ∈ U, u x = 1) : push f u T = T := by
  rw [push_congr hT hf (v := fun _ => 1) hu]
  refine DFunLike.congr_fun (g := AlgHom.id ℝ Table) (algHom_ext fun w => ?_) T
  rw [push_X,C_1,one_mul]
  rfl

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
