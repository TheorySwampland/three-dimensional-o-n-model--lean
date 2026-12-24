module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Form
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The lattice curvature is invariant under translations and under the
exchange of the first two axes. It lies between zero and the contact term,
continuity/pressure-reverse.md, lines 26–50. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical (PreservesBonds integral_torusLaw_affine)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- Nonnegative curvature on the periodic prisms. -/
def Nonnegative (β : ℝ) (i j : Fin N) : Prop :=
  ∀ (z : ℕ × ℕ) (a : Prism (side z.1) (side z.2) × Fin 3 → ℝ),
    0 ≤ torusCurvature β (sideMap z) i j a

theorem Nonnegative.form (h : Nonnegative β i j) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (a : Table) : 0 ≤ form β i j a a := by
  rw [form_self]
  exact ge_of_tendsto' (tendsto_curvature hβ hz a) fun z => h z _

theorem form_le (hβ : 0 ≤ β) (h : i ≠ j) (a : Table) : form β i j a a ≤ β * energy a := by
  rw [form_self,latticeCurvature]
  have h2 : 0 ≤ ∫ σ, (latticeFlow β i j a σ)^2 ∂(isotropicState N β).toMeasure :=
    integral_nonneg fun σ => sq_nonneg _
  have h1 : ∫ σ, latticeCost β i j a σ ∂(isotropicState N β).toMeasure ≤ β * energy a := by
    have hi : Integrable (latticeCost (N := N) β i j a) (isotropicState N β).toMeasure :=
      (continuous_latticeCost a).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_mono hi (integrable_const (β * energy a)) fun σ => ?_).trans_eq (by simp)
    unfold latticeCost energy Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_of_le_one_right
      (mul_nonneg hβ (sq_nonneg _)) (contact_le_one h _ _)
  linarith only [h1,h2]

theorem Nonnegative.abs_form_le (hn : Nonnegative β i j) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (h : i ≠ j) (a b : Table) :
    |Spectrum.form β i j a b| ≤ β * (Real.sqrt (energy a) * Real.sqrt (energy b)) := by
  have hs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le
    (Spectrum.form β i j) (hn.form hβ hz) a b
  rw [form_symm b a] at hs
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have ha := form_le (β := β) hβ.le h a
  have hb := form_le (β := β) hβ.le h b
  have hm := mul_le_mul ha hb (hn.form hβ hz b) (mul_nonneg hβ.le (energy_nonneg a))
  have he : (β * (Real.sqrt (energy a) * Real.sqrt (energy b)))^2 =
      β * energy a * (β * energy b) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (energy_nonneg a),Real.sq_sqrt (energy_nonneg b)]
    ring
  rw [he,sq]
  exact hs.trans hm

theorem form_map {φ : Site × Fin 3 → Site × Fin 3}
    (hk : ∀ e f, kernel β i j (φ e) (φ f) = kernel β i j e f) (a b : Table) :
    form β i j (a.mapDomain φ) (b.mapDomain φ) = form β i j a b := by
  rw [form,Finsupp.linearCombination_mapDomain,Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Function.comp_apply,
    Finsupp.linearCombination_mapDomain]
  congr 2
  exact congrArg (Finsupp.linearCombination ℝ) (funext fun f => hk e f)

/-- The scalar function placed on the bonds of one direction. -/
def lift (k : Fin 3) (f : Site →₀ ℝ) : Table := f.mapDomain fun x => (x,k)

theorem lift_apply (k l : Fin 3) (f : Site →₀ ℝ) (x : Site) :
    lift k f (x,l) = if l = k then f x else 0 := by
  have hi : Function.Injective fun x : Site => (x,k) := fun _ _ h => congrArg Prod.fst h
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply_of_injective hi f x
  · exact Finsupp.mapDomain_of_notMem_range f (x,l) fun ⟨y,hy⟩ => h (congrArg Prod.snd hy).symm

theorem lift_add (k : Fin 3) (f g : Site →₀ ℝ) : lift k (f + g) = lift k f + lift k g :=
  Finsupp.mapDomain_add

theorem energy_map {X Y : Type*} {g : X → Y} (hg : Function.Injective g) (f : X →₀ ℝ) :
    energy (f.mapDomain g) = energy f :=
  Finsupp.sum_mapDomain_index_inj hg

theorem energy_lift (k : Fin 3) (f : Site →₀ ℝ) : energy (lift k f) = energy f :=
  energy_map (fun _ _ h => congrArg Prod.fst h) f

/-- The translate which reads the function at `x + y`. -/
def move (y : Site) (f : Site →₀ ℝ) : Site →₀ ℝ := f.mapDomain fun x => x - y

theorem move_apply (y : Site) (f : Site →₀ ℝ) (x : Site) : move y f x = f (x + y) := by
  have hi : Function.Injective fun x : Site => x - y := sub_left_injective
  have h := Finsupp.mapDomain_apply_of_injective hi f (x + y)
  rwa [add_sub_cancel_right] at h

theorem kernel_translate (y : Site)
    (e f : Site × Fin 3) :
    kernel β i j (e.1 - y,e.2) (f.1 - y,f.2) = kernel β i j e f := by
  have ht := (isotropicState_spec N β).1 (-y)
  have h {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
      ∫ σ, F (fun x => σ (-y + x)) ∂(isotropicState N β).toMeasure =
        ∫ σ, F σ ∂(isotropicState N β).toMeasure := by
    rw [← integral_map ht.measurable.aemeasurable hF.aestronglyMeasurable,ht.map_eq]
  have hs (e : Site × Fin 3) : bondCurrent (N := N) i j (e.1 - y,e.2) =
      fun σ => bondCurrent i j e (fun x => σ (-y + x)) := by
    funext σ
    simp only [bondCurrent,← add_assoc,neg_add_eq_sub]
  have hc : bondContact (N := N) i j (e.1 - y,e.2) =
      fun σ => bondContact i j e (fun x => σ (-y + x)) := by
    funext σ
    simp only [bondContact,← add_assoc,neg_add_eq_sub]
  have hd : ((e.1 - y,e.2) = (f.1 - y,f.2)) ↔ e = f := by
    rw [Prod.ext_iff,Prod.ext_iff,sub_left_inj]
  have h1 := h (continuous_bondContact (N := N) (i := i) (j := j) e)
  have h2 := h ((continuous_bondCurrent (N := N) (i := i) (j := j) e).mul
    (continuous_bondCurrent (N := N) (i := i) (j := j) f))
  simp only [Pi.mul_apply] at h2
  simp only [kernel,hs,hc,hd,h1,h2]

theorem form_move (y : Site) (k l : Fin 3)
    (f g : Site →₀ ℝ) :
    form β i j (lift k (move y f)) (lift l (move y g)) = form β i j (lift k f) (lift l g) := by
  have h (k : Fin 3) (f : Site →₀ ℝ) : lift k (move y f) =
      (lift k f).mapDomain fun e : Site × Fin 3 => (e.1 - y,e.2) := by
    rw [lift,move,lift,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    rfl
  rw [h,h]
  exact form_map (fun e f => kernel_translate y e f) _ _

/-- Exchange of the first two coordinates. -/
def turnSite (x : Site) : Site := x ∘ Equiv.swap 0 1

theorem turnSite_involutive : Function.Involutive turnSite := fun x => by
  funext k
  simp [turnSite]

theorem turnSite_add (x y : Site) : turnSite (x + y) = turnSite x + turnSite y := rfl

theorem turnSite_single (k : Fin 3) :
    turnSite (Pi.single k 1) = Pi.single (Equiv.swap 0 1 k) 1 := by
  funext l
  simp only [turnSite,Function.comp_apply,Pi.single_apply]
  exact if_congr ⟨fun h => by rw [← h,Equiv.swap_apply_self],
    fun h => by rw [h,Equiv.swap_apply_self]⟩ rfl rfl

theorem integral_turn (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    ∫ σ, F (σ ∘ turnSite) ∂(isotropicState N β).toMeasure =
      ∫ σ, F σ ∂(isotropicState N β).toMeasure := by
  have hc : Continuous fun σ : SpinConfiguration N => F (σ ∘ turnSite) :=
    hF.comp (continuous_pi fun x => continuous_apply (turnSite x))
  have hd : Tendsto (fun k : ℕ => (k,k)) atTop (atTop : Filter (ℕ × ℕ)) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  refine tendsto_nhds_unique ((tendsto_reading hβ hz hc).comp hd)
    (((tendsto_reading hβ hz hF).comp hd).congr fun k => ?_)
  let e : Prism (side k) (side k) ≃+ Prism (side k) (side k) :=
    { toFun := fun x => (x.2.1,x.1,x.2.2)
      invFun := fun x => (x.2.1,x.1,x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have he : PreservesBonds (sideMap (k,k)) e (Equiv.swap 0 1) := by
    intro l
    left
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    · rw [Equiv.swap_apply_left]
      ext <;> simp [e,prismMap]
    · rw [Equiv.swap_apply_right]
      ext <;> simp [e,prismMap]
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      ext <;> simp [e,prismMap]
  have h := integral_torusLaw_affine (sideMap (k,k)) e (Equiv.swap 0 1) he 0 β
    (fun η => F (extendPeriod (sideMap (k,k)) η))
  refine h.symm.trans (integral_congr_ae (.of_forall fun η => congrArg F (funext fun x => ?_)))
  change η (0 + e (sideMap (k,k) x)) = η (sideMap (k,k) (turnSite x))
  rw [zero_add]
  rfl

theorem kernel_turn (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (e f : Site × Fin 3) :
    kernel β i j (turnSite e.1,Equiv.swap 0 1 e.2) (turnSite f.1,Equiv.swap 0 1 f.2) =
      kernel β i j e f := by
  have ha (e : Site × Fin 3) : turnSite e.1 + Pi.single (Equiv.swap 0 1 e.2) 1 =
      turnSite (e.1 + Pi.single e.2 1) := by rw [turnSite_add,turnSite_single]
  have hs (e : Site × Fin 3) : bondCurrent (N := N) i j (turnSite e.1,Equiv.swap 0 1 e.2) =
      fun σ => bondCurrent i j e (σ ∘ turnSite) := by
    funext σ
    simp only [bondCurrent,ha,Function.comp_apply]
  have hc : bondContact (N := N) i j (turnSite e.1,Equiv.swap 0 1 e.2) =
      fun σ => bondContact i j e (σ ∘ turnSite) := by
    funext σ
    simp only [bondContact,ha,Function.comp_apply]
  have hd : ((turnSite e.1,Equiv.swap 0 1 e.2) = (turnSite f.1,Equiv.swap 0 1 f.2)) ↔ e = f := by
    rw [Prod.ext_iff,Prod.ext_iff,turnSite_involutive.injective.eq_iff,
      (Equiv.swap (0 : Fin 3) 1).injective.eq_iff]
  have h1 := integral_turn hβ hz (continuous_bondContact (N := N) (i := i) (j := j) e)
  have h2 := integral_turn hβ hz ((continuous_bondCurrent (N := N) (i := i) (j := j) e).mul
    (continuous_bondCurrent (N := N) (i := i) (j := j) f))
  simp only [Pi.mul_apply] at h2
  simp only [kernel,hs,hc,hd,h1,h2]

/-- Tables in the second direction are tables in the first one after an
exchange of coordinates. -/
theorem form_turn (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (f : Site →₀ ℝ) :
    form β i j (lift 1 f) (lift 1 f) =
      form β i j (lift 0 (f.mapDomain turnSite)) (lift 0 (f.mapDomain turnSite)) := by
  have h : lift 0 (f.mapDomain turnSite) =
      (lift 1 f).mapDomain fun e : Site × Fin 3 => (turnSite e.1,Equiv.swap 0 1 e.2) := by
    rw [lift,lift,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    rfl
  rw [h]
  exact (form_map (fun e f => kernel_turn hβ hz e f) _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
