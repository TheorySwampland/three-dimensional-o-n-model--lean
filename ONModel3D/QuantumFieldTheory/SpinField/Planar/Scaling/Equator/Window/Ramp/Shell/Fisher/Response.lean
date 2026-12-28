module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.ReadRisk

/-! The prediction difference at each physical site is the sum of
the two component gains. Restricting a budget to a set of sites
corresponds exactly to a coordinate mask before integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic
open NonGaussian (betaChi)
open scoped ENNReal

variable {U J P W V : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} {X : ℝ} {Z : (↥W × Fin 2) → Channel.Field → ℝ}

def marker (V : Finset Site) (z : ↥W × Fin 2) : ℝ :=
  if z.1.val ∈ V then 1 else 0

def reply (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (Z : (↥W × Fin 2) → Channel.Field → ℝ)
    (u v : (↥W × Fin 2) → ℝ) (t : ℝ) (x : Site) : ℝ :=
  if hx : x ∈ W then ∑ i : Fin 2, ∫ p, more ν X U J P D A Z u v p t (⟨x,hx⟩,i)
    ∂Magnetic.law ν X A else 0

theorem reply_nonneg (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (Z : (↥W × Fin 2) → Channel.Field → ℝ)
    (u v : (↥W × Fin 2) → ℝ) (t : ℝ) (x : Site) :
    0 ≤ reply ν X U J P D A Z u v t x := by
  unfold reply
  split
  · exact sum_nonneg fun _ _ => integral_nonneg fun _ => more_nonneg ..
  exact le_rfl

theorem measurable_reply (ν : Channel.State) (X : ℝ) (J : Finset Site) (hp : P ⊆ U)
    (D : Finset White.Tag) (A : Finset Tag) (hz : ∀ j, Continuous (Z j))
    (u v : (↥W × Fin 2) → ℝ) (x : Site) :
    Measurable (fun t => reply ν X U J P D A Z u v t x) := by
  by_cases hx : x ∈ W
  · simp only [reply,dite_eq_left hx]
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_more ν X J hp D A hz u v (⟨x,hx⟩,i)).stronglyMeasurable.integral_prod_right'
        (ν := Magnetic.law ν X A)).measurable
  simp only [reply,dite_eq_right hx]
  exact measurable_const

theorem reply_sum (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hz : ∀ j, Continuous (Z j)) (hl : ∀ j, DependsOn (Z j) (U : Set Site))
    (u v : (↥W × Fin 2) → ℝ) (hv : V ⊆ W) (t : ℝ) :
    ENNReal.ofReal (∑ x ∈ V, reply ν X U J P D A Z u v t x) =
      ∫⁻ p, ENNReal.ofReal (∑ z, marker V z * more ν X U J P D A Z u v p t z)
        ∂Magnetic.law ν X A := by
  let R := fun z p => more ν X U J P D A Z u v p t z
  have hi (z : ↥W × Fin 2) : Integrable (fun p => marker V z * R z p) (Magnetic.law ν X A) :=
    (more_integral X hν hj hp hd ha hz hl u v t z).1.const_mul _
  have hs : W.filter (· ∈ V) = V := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨hv h,h⟩⟩
  have hn (p : Sample) : 0 ≤ ∑ z, marker V z * R z p := by
    refine sum_nonneg fun z _ => mul_nonneg ?_ (more_nonneg ..)
    unfold marker
    split <;> simp
  have he : (∑ x ∈ V, reply ν X U J P D A Z u v t x) =
      ∑ x ∈ W, if x ∈ V then reply ν X U J P D A Z u v t x else 0 := by
    rw [← sum_filter,hs]
  have hi' : Integrable (fun p => ∑ z, marker V z * R z p) (Magnetic.law ν X A) :=
    integrable_finsetSum _ fun z _ => hi z
  change _ = ∫⁻ p, ENNReal.ofReal (∑ z, marker V z * R z p) ∂Magnetic.law ν X A
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
  refine congrArg ENNReal.ofReal ?_
  rw [integral_finsetSum _ (fun z _ => hi z),Fintype.sum_prod_type,he,← sum_attach W,attach_eq_univ]
  apply sum_congr rfl
  intro x _
  by_cases hx : x.val ∈ V
  · simp only [reply,dite_eq_left x.property,marker,hx,ite_true,one_mul,R]
  simp only [marker,hx,ite_false,zero_mul,integral_zero,sum_const_zero]

theorem reply_budget (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hz : ∀ j, Continuous (Z j)) (hl : ∀ j, DependsOn (Z j) (U : Set Site))
    (u v : (↥W × Fin 2) → ℝ) (hv : V ⊆ W) {K : ℝ} (hk : 0 ≤ K)
    (hb : (∫⁻ t in Set.Icc (0:ℝ) 1, ∫⁻ p,
      ENNReal.ofReal (∑ z, marker V z * more ν X U J P D A Z u v p t z)
        ∂Magnetic.law ν X A) ≤ ENNReal.ofReal K) :
    (∀ x ∈ V, IntegrableOn (fun t => reply ν X U J P D A Z u v t x) (Set.Icc (0:ℝ) 1)) ∧
    ∑ x ∈ V, (∫ t in Set.Icc (0:ℝ) 1, reply ν X U J P D A Z u v t x) ≤ K := by
  let G := fun x t => reply ν X U J P D A Z u v t x
  let S := fun t => ∑ x ∈ V, G x t
  have hm (x : Site) : Measurable (G x) := measurable_reply ν X J hp D A hz u v x
  have hn (x : Site) (t : ℝ) : 0 ≤ G x t := reply_nonneg ..
  have hs : Measurable S := Finset.measurable_fun_sum _ fun x _ => hm x
  have h₀ : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), 0 ≤ S t :=
    ae_of_all _ fun t => sum_nonneg fun x _ => hn x t
  have h₁ : (∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal (S t)) ≤ ENNReal.ofReal K :=
    (lintegral_congr (fun t => reply_sum X hν hj hp hd ha hz hl u v hv t)).le.trans hb
  have hi : Integrable S (volume.restrict (Set.Icc (0:ℝ) 1)) :=
    ⟨hs.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h₀).mpr
      (lt_of_le_of_lt h₁ ENNReal.ofReal_lt_top)⟩
  have hg (x : Site) (hx : x ∈ V) :
      Integrable (G x) (volume.restrict (Set.Icc (0:ℝ) 1)) := by
    refine hi.mono' (hm x).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hn x t)]
    exact single_le_sum (f := fun y => G y t) (fun y _ => hn y t) hx
  refine ⟨hg,?_⟩
  change ∑ x ∈ V, (∫ t in Set.Icc (0:ℝ) 1, G x t) ≤ K
  rw [← integral_finsetSum _ hg]
  exact (ENNReal.ofReal_le_ofReal_iff hk).mp
    ((ofReal_integral_eq_lintegral_ofReal hi h₀).le.trans h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
