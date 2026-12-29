module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The radial vector of a table in the unit ball. The scalar product is the
correlation across the unit sphere, and dilations of the table act as
the radial semigroup. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT MvPolynomial
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Stress.Insertion.Radial (Space Good flow UnitRadius BoundedOrbit)
open scoped InnerProductSpace

namespace Table

variable {K : Kernel 2} {Δ t ρ : ℝ} {U : Set (Point 2)} {S T : Table}
    {s : Finset (Fin 2 × Point 2)}

/-- The vector of a table in the radial space of the unit ball. -/
def state (K : Kernel 2) (Δ : ℝ) : Table →ₗ[ℝ] Space (magneticExtension K) Δ :=
  (basisMonomials (Fin 2 × Point 2) ℝ).constr ℝ fun m =>
    Stress.Insertion.Radial.state (magneticExtension K) Δ
      (fun i => (m.support.equivFin.symm i).val.1) (fun i => (m.support.equivFin.symm i).val.2)

theorem state_word (K : Kernel 2) (Δ : ℝ) (s : Finset (Fin 2 × Point 2)) :
    state K Δ (word s) = Stress.Insertion.Radial.state (magneticExtension K) Δ
      (fun i => (s.equivFin.symm i).val.1) (fun i => (s.equivFin.symm i).val.2) := by
  classical
  let m : (Fin 2 × Point 2) →₀ ℕ := ∑ v ∈ s, Finsupp.single v 1
  have hm : m.support = s := by
    ext w
    rw [Finsupp.mem_support_iff,Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply,Finset.sum_ite_eq']
    by_cases h : w ∈ s <;> simp [h]
  have he : word s = basisMonomials (Fin 2 × Point 2) ℝ m := by
    rw [coe_basisMonomials]
    exact (monomial_sum_one s fun v => Finsupp.single v 1).symm
  rw [he,state,Module.Basis.constr_basis,hm]

theorem good_points {s : Finset (Fin 2 × Point 2)} (hs : ∀ v ∈ s, v.2 ∈ Inner 0 1)
    (hi : Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2))) {n : ℕ} (e : Fin n ≃ s) :
    Good fun i => (e i).val.2 := by
  refine ⟨fun i j h => e.injective (Subtype.ext (hi (e i).property (e j).property h)),
    fun i => (hs _ (e i).property).1,fun i => ?_⟩
  have h := (hs _ (e i).property).2
  rwa [sub_zero] at h

theorem state_enum (hK : (magneticExtension K).IsConformal fun _ => Δ)
    (hs : ∀ v ∈ s, v.2 ∈ Inner 0 1) (hi : Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2)))
    {n : ℕ} (e : Fin n ≃ s) : Stress.Insertion.Radial.state (magneticExtension K) Δ
      (fun i => (e i).val.1) (fun i => (e i).val.2) = state K Δ (word s) := by
  have hn : n = s.card := by simpa using Fintype.card_congr e
  subst hn
  rw [state_word]
  have h := Current.SpinOne.state_comp hK (fun i => (s.equivFin.symm i).val.1)
    (good_points hs hi s.equivFin.symm) (e.trans s.equivFin)
  have hπ (i) : s.equivFin.symm ((e.trans s.equivFin) i) = e i := s.equivFin.symm_apply_apply _
  have h' : Stress.Insertion.Radial.state (magneticExtension K) Δ
      (fun i => (s.equivFin.symm ((e.trans s.equivFin) i)).val.1)
      (fun i => (s.equivFin.symm ((e.trans s.equivFin) i)).val.2) = _ := h
  simp only [hπ] at h'
  exact h'

/-- The scalar product is the correlation across the unit sphere. -/
theorem inner_state (hK : (magneticExtension K).IsConformal fun _ => Δ)
    (hS : S ∈ Clean (Inner 0 1)) (hT : T ∈ Clean (Inner 0 1)) :
    ⟪state K Δ S,state K Δ T⟫_ℝ = value K (act Δ (sphere 0 1 one_pos) S * T) := by
  classical
  let ι := sphere 0 1 one_pos
  refine clean_induction (p := fun S => ⟪state K Δ S,state K Δ T⟫_ℝ =
    value K (act Δ ι S * T)) hS (fun s hs hi => ?_) (by simp)
    (fun _ _ h₁ h₂ => by simp only [map_add,inner_add_left,add_mul,h₁,h₂])
    (fun a _ h => by simp only [map_smul,real_inner_smul_left,smul_mul_assoc,h,smul_eq_mul])
  refine clean_induction (p := fun T => ⟪state K Δ (word s),state K Δ T⟫_ℝ =
    value K (act Δ ι (word s) * T)) hT (fun t ht hj => ?_) (by simp)
    (fun _ _ h₁ h₂ => by simp only [map_add,inner_add_right,mul_add,h₁,h₂])
    (fun a _ h => by simp only [map_smul,real_inner_smul_right,mul_smul_comm,h,smul_eq_mul])
  have hne {x : Point 2} (hx : x ∈ Inner 0 1) : x ≠ ι.pole := hx.1
  have hf : Set.InjOn ι.map (Inner 0 1) := fun x hx y hy he =>
    Motion.injective (hne hx) (hne hy) he
  let s' := s.image (Prod.map id ι.map)
  have hs' : ∀ v ∈ s', v.2 ∈ Outer 0 1 := fun v hv => by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact sphere_inner one_pos (hs w hw)
  have hinj : Set.InjOn (Prod.map id ι.map : Fin 2 × Point 2 → Fin 2 × Point 2) s :=
    fun v hv w hw he => Prod.ext (Prod.ext_iff.mp he).1
      (hf (hs v hv) (hs w hw) (Prod.ext_iff.mp he).2)
  have hi' : Set.InjOn Prod.snd (s' : Set (Fin 2 × Point 2)) := by
    rintro _ hv' _ hw' he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv')
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw')
    exact congrArg _ (hi hv hw (hf (hs v hv) (hs w hw) he))
  have hd : ∀ v ∈ s', ∀ w ∈ t, v.2 ≠ w.2 := fun v hv w hw he => by
    have h₁ : 1 < radius (v.2 - 0) := hs' v hv
    have h₂ := (ht w hw).2
    rw [he] at h₁
    exact (h₁.trans h₂).false
  have hdis : Disjoint s' t := Finset.disjoint_left.mpr fun v hv hw => hd v hv v hw rfl
  have hu : Set.InjOn Prod.snd ((s' ∪ t : Finset _) : Set (Fin 2 × Point 2)) := by
    rw [Finset.coe_union,Set.injOn_union (Finset.disjoint_coe.mpr hdis)]
    exact ⟨hi',hj,fun v hv w hw => hd v hv w hw⟩
  let F : Fin s.card ⊕ Fin t.card → (s' ∪ t : Finset (Fin 2 × Point 2)) := Sum.elim
    (fun i => ⟨Prod.map id ι.map (s.equivFin.symm i).val,Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (s.equivFin.symm i).property)⟩)
    (fun i => ⟨(t.equivFin.symm i).val,Finset.mem_union_right _ (t.equivFin.symm i).property⟩)
  have hF : Function.Bijective F := by
    constructor
    · rintro (i | i) (j | j) h
      · have h' := hinj (s.equivFin.symm i).property (s.equivFin.symm j).property
          (congrArg Subtype.val h)
        exact congrArg _ (s.equivFin.symm.injective (Subtype.ext h'))
      · exact (hd _ (Finset.mem_image_of_mem _ (s.equivFin.symm i).property) _
          (t.equivFin.symm j).property (congrArg (fun v => v.val.2) h)).elim
      · exact (hd _ (Finset.mem_image_of_mem _ (s.equivFin.symm j).property) _
          (t.equivFin.symm i).property (congrArg (fun v => v.val.2) h).symm).elim
      · have h' : (F (.inr i)).val = (F (.inr j)).val := congrArg Subtype.val h
        exact congrArg _ (t.equivFin.symm.injective (Subtype.ext h'))
    · rintro ⟨v,hv⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
        exact ⟨.inl (s.equivFin ⟨w,hw⟩),Subtype.ext (by simp [F])⟩
      · exact ⟨.inr (t.equivFin ⟨v,hv⟩),Subtype.ext (by simp [F])⟩
  let e : Fin (s.card + t.card) ≃ (s' ∪ t : Finset (Fin 2 × Point 2)) :=
    finSumFinEquiv.symm.trans (Equiv.ofBijective F hF)
  have hgs := good_points hs hi s.equivFin.symm
  have hgt := good_points ht hj t.equivFin.symm
  have hun : word s' * word t = word (s' ∪ t) := (Finset.prod_union hdis).symm
  rw [state_word,state_word,Stress.Insertion.Radial.inner_state hK _ hgs _ hgt,act,
    push_word _ hf hs,smul_mul_assoc,map_smul,hun,value_word,← entry_eq (symmetric hK) hu e,
    smul_eq_mul]
  unfold Stress.Insertion.Radial.pairing
  refine congrArg₂ (·*·) ?_ ?_
  · have hp : ∏ v ∈ s, ι.weight v.2^Δ = ∏ i, ι.weight (s.equivFin.symm i).val.2^Δ := by
      rw [← Finset.prod_attach]
      exact (Equiv.prod_comp s.equivFin.symm (fun v : s => ι.weight v.val.2^Δ)).symm
    rw [hp,Stress.Insertion.Radial.Word.scale,← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hr := Stress.Geometry.radius_pos (hs _ (s.equivFin.symm i).property).1
    change (radius (s.equivFin.symm i).val.2^(2*Δ))⁻¹ =
      ((1:ℝ)^2 / radius ((s.equivFin.symm i).val.2 - 0)^2)^Δ
    rw [sub_zero,one_pow,one_div,Real.inv_rpow (by positivity),← Real.rpow_two,
      ← Real.rpow_mul hr.le]
  · have hl : Fin.append (fun i => (s.equivFin.symm i).val.1) (fun i => (t.equivFin.symm i).val.1) =
        fun i => (e i).val.1 := by
      funext i
      cases i using Fin.addCases <;> simp [e,F]
    have hx : Fin.append (inversion ∘ fun i => (s.equivFin.symm i).val.2)
        (fun i => (t.equivFin.symm i).val.2) = fun i => (e i).val.2 := by
      funext i
      cases i using Fin.addCases with
      | left i =>
        have hm : ι.map (s.equivFin.symm i).val.2 = inversion (s.equivFin.symm i).val.2 := by
          change (0 : Point 2) + (1:ℝ)^2 • (1 : Stress.Tensor).mulVec (inversion (_ - 0)) = _
          rw [zero_add,one_pow,one_smul,Matrix.one_mulVec,sub_zero]
        simp [e,F,hm]
      | right i => simp [e,F]
    rw [← hl,← hx]
    exact congrFun (magneticExtension_spin K _ _) _

/-- Dilation of a table is the radial semigroup. -/
theorem state_stretch (hK : (magneticExtension K).IsConformal fun _ => Δ)
    (hb : BoundedOrbit (magneticExtension K) Δ) (ht : UnitRadius t)
    (hT : T ∈ Clean (Inner 0 1)) :
    state K Δ (stretch Δ t T) = flow (magneticExtension K) Δ t (state K Δ T) := by
  classical
  refine clean_induction (p := fun T => state K Δ (stretch Δ t T) =
    flow (magneticExtension K) Δ t (state K Δ T)) hT (fun s hs hi => ?_) (by simp)
    (fun _ _ h₁ h₂ => by simp only [map_add,h₁,h₂]) (fun a _ h => by simp only [map_smul,h])
  have hf : Function.Injective fun x : Point 2 => t • x := smul_right_injective _ ht.1.ne'
  let s' := s.image (Prod.map id fun x => t • x)
  have hinj : Function.Injective (Prod.map id (fun x => t • x) :
      Fin 2 × Point 2 → Fin 2 × Point 2) := Function.injective_id.prodMap hf
  have hs' : ∀ v ∈ s', v.2 ∈ Inner 0 1 := fun v hv => by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨smul_ne_zero ht.1.ne' (hs w hw).1,?_⟩
    have h := (hs w hw).2
    rw [sub_zero] at h
    change radius (t • w.2 - 0) < 1
    rw [sub_zero,Stress.Geometry.radius_smul ht.1.le]
    exact (mul_le_of_le_one_left (radius_nonneg _) ht.2).trans_lt h
  have hi' : Set.InjOn Prod.snd (s' : Set (Fin 2 × Point 2)) := by
    rintro _ hv' _ hw' he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv')
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw')
    exact congrArg _ (hi hv hw (hf he))
  let e : Fin s.card ≃ s' := s.equivFin.symm.trans (Equiv.ofBijective
    (fun v => ⟨Prod.map id (fun x => t • x) v.val,Finset.mem_image_of_mem _ v.property⟩)
    ⟨fun v w h => Subtype.ext (hinj (congrArg Subtype.val h)),fun ⟨v,hv⟩ => by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨⟨w,hw⟩,rfl⟩⟩)
  have hg := good_points hs hi s.equivFin.symm
  rw [stretch,push_word _ hf.injOn (U := Set.univ) (fun _ _ => Set.mem_univ _),map_smul,
    ← state_enum hK hs' hi' e,state_word,Finset.prod_const]
  have h := Stress.Insertion.Radial.flow_vector hK hb ht (hg.word fun i => (s.equivFin.symm i).val.1)
  rw [Stress.Insertion.Radial.vector_eq_state] at h
  exact h.symm

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
