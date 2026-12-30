module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A chain of readings near one vertical line, multiplied by its reflection
in a distant vertical plane, is a word of separated readings. The Cauchy
inequality of the reflection separates readings from the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (level mirror mirror_apply level_subset_upper)
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate.Door
open Recovery.Plane.Sheet.Mirror (reflection half mean integral_mean cauchy_half reflected_square
  reflection_preserving)
open Equator.Plane.Bridge (Config)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped ComplexConjugate

variable {ν : ProbabilityMeasure Config} {j : Fin 3} {m : ℤ}

/-- Both sides of the plane are replaced by their reflected squares. -/
theorem cauchy_both (hν : IsFreeBoundaryState betaChi ν) {b : Bool} {F Z : Config → ℂ}
    (hF : MemLp F 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure)
    (hFm : Measurable[observed 2 (half b j m)] F) (hZm : Measurable[observed 2 (half (!b) j m)] Z) :
    ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖^2 ≤
      ‖∫ σ, F σ * conj (F (reflection j m σ)) ∂ν.toMeasure‖ *
        ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂ν.toMeasure‖ := by
  let P := mean ν j m Z
  have hP : MemLp P 2 ν.toMeasure := hZ.condExp one_le_two
  have hlevel : Measurable[observed 2 (level j m)] P := stronglyMeasurable_condExp.measurable
  have hPm : Measurable[observed 2 (half (!b) j m)] P := hlevel.mono (observed_mono (by
    cases b
    · exact level_subset_upper j m
    · exact fun u hu => (show u j ≤ m from le_of_eq hu))) le_rfl
  have hF' : Measurable[observed 2 (half (!(!b)) j m)] F := by rwa [Bool.not_not]
  have h := cauchy_half hν (b := !b) hP hF hPm hF'
  have he : (∫ σ, F σ * Z σ ∂ν.toMeasure) = ∫ σ, P σ * F σ ∂ν.toMeasure := by
    rw [integral_mean hν hF hFm hZ hZm]
    exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  rw [he,reflected_square hν hZ hZm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),mul_comm]
  exact h

/-- The reading reflected in the coordinate plane through its centre. -/
def turned (j : Fin 3) (F : Observable) : Observable := fun σ => F (reflection j 0 σ)

theorem turned_prediction (j : Fin 3) (F : Observable) (n : ℕ) :
    prediction (turned j F) n = prediction F n := by
  have h := Stress.Fixed.prediction_signedPermutation F n (Equiv.refl _) (fun i => decide (i ≠ j))
  rw [← h]
  congr 1
  funext σ
  refine congrArg F (funext fun u => congrArg σ (funext fun i => ?_))
  by_cases hi : i = j
  · subst hi
    rw [mirror_apply]
    simp [signedPermutation,Stress.direction]
  · refine (Function.update_of_ne hi _ _).trans ?_
    simp [signedPermutation,Stress.direction,hi]

theorem turned_depends {F : Observable} {s : ℕ} (hd : DependsOn F (box s : Set Site)) :
    DependsOn (turned j F) (box s : Set Site) := by
  intro σ τ he
  refine hd fun u hu => he _ ?_
  have h := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hu
  refine (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
  have hi := h i
  by_cases hij : i = j
  · subst hij
    rw [mirror_apply]
    omega
  · rw [show mirror j 0 u i = u i from Function.update_of_ne hij _ _]
    exact hi

theorem reflection_continuous (j : Fin 3) (m : ℤ) : Continuous (reflection j m) :=
  continuous_pi fun x => continuous_apply (mirror j m x)

theorem part_continuous {F : Observable} (hF : Continuous F) (i : ℕ) : Continuous (part F i) := by
  unfold part piece
  split
  · exact hF.comp (Scaling.Collision.Replica.Reflect.continuous_flip 0 0)
  · exact hF

theorem part_depends {F : Observable} {s : ℕ} (hd : DependsOn F (box s : Set Site)) (i : ℕ) :
    DependsOn (part F i) (box s : Set Site) := by
  unfold part piece
  split
  · exact flip_depends hd
  · exact hd

/-- The place of a reading or of its reflected copy. -/
def site (j : Fin 3) (m : ℤ) (a b : ℕ) (i : ℕ) (r : Bool) : Site :=
  lift (place a b i) + if r then Pi.single j (2*m) else 0

/-- The reflected square of a chain of readings with bounded ends. -/
theorem left_bound {C : ℝ}
    (hC : ∀ (L : Type) [Fintype L] (s : ℕ), 1 ≤ s →
      ∀ (x : L → Site) (Z : L → Observable) (H : Observable) (K : ℝ),
        (Pairwise fun i j => 32 * (s : ℝ) ≤ ‖x i - x j‖) →
        (∀ i, Continuous (Z i)) → (∀ i, DependsOn (Z i) (box s : Set Site)) →
        (∀ i, Far s (x i) H) → Continuous H → (∀ σ, |H σ| ≤ K) →
        |∫ σ, (∏ i, Z i (shift (x i) σ)) * H σ ∂ν.toMeasure| ≤ K * ∏ i, C * prediction (Z i) s)
    {s a b : ℕ} (hs : 1 ≤ s) (ha : 16*s ≤ a) (hb : 16*s ≤ b) (hj : j ≠ 0) (hm : 16*(s:ℤ) ≤ |m|)
    {F : Observable} (hF : Continuous F) (hd : DependsOn F (box s : Set Site))
    {A : Finset Site} (hA : ∀ u ∈ A, u 0 = 0) {v : Observable} (hv : Continuous v)
    (hvd : DependsOn v (A : Set Site)) {K : ℝ} (hK : ∀ σ, |v σ| ≤ K) (k : ℕ) :
    let Φ (σ : Config) : ℝ := v σ *
      (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
        v (shift (lift (2*k*(a+b))) σ)
    |∫ σ, Φ σ * Φ (reflection j m σ) ∂ν.toMeasure| ≤ K^4 * ((C * prediction F s)^2)^(2*k) := by
  intro Φ
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (Stress.Fixed.exterior 0))
  have hs₀ : (0:ℝ) ≤ s := Nat.cast_nonneg s
  let e := 2*k*(a+b)
  let Z (p : Fin (2*k) × Bool) : Observable := if p.2 then turned j (part F p.1) else part F p.1
  let x (p : Fin (2*k) × Bool) : Site := site j m a b p.1 p.2
  let w (σ : Config) : ℝ := v σ * v (reflection j m σ)
  let H (σ : Config) : ℝ := w σ * w (shift (lift e) σ)
  have hx0 (i : ℕ) (r : Bool) : site j m a b i r 0 = place a b i := by
    cases r <;> simp [site,lift,hj]
  have hxj (i : ℕ) (r : Bool) : site j m a b i r j = if r then 2*m else 0 := by
    cases r <;> simp [site,lift,hj]
  have hp0 (p : Fin (2*k) × Bool) : x p 0 = place a b p.1 := hx0 p.1 p.2
  have hpj (p : Fin (2*k) × Bool) : x p j = if p.2 then 2*m else 0 := hxj p.1 p.2
  have hw : Continuous w := hv.mul (hv.comp (reflection_continuous j m))
  have hH : Continuous H := hw.mul (hw.comp (continuous_shift _))
  have hwK (σ : Config) : |w σ| ≤ K^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hK _) (hK _) (abs_nonneg _) hK₀
  have hHK (σ : Config) : |H σ| ≤ K^4 := by
    rw [abs_mul]
    exact (mul_le_mul (hwK _) (hwK _) (abs_nonneg _) (sq_nonneg K)).trans_eq (by ring)
  let B := A ∪ A.image (mirror j m)
  have hB (u : Site) (hu : u ∈ B) : u 0 = 0 := by
    rcases Finset.mem_union.mp hu with h | h
    · exact hA u h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (Function.update_of_ne hj.symm _ _).trans (hA q hq)
  have hwd : DependsOn w (B : Set Site) := fun σ τ he => congrArg₂ (· * ·)
    (hvd fun u hu => he u (Finset.mem_union_left _ hu))
    (hvd fun u hu => he _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
  have hsep : Pairwise fun p q => 32 * (s : ℝ) ≤ ‖x p - x q‖ := by
    intro p q hpq
    by_cases hi : (p.1:ℕ) = q.1
    · have hr : p.2 ≠ q.2 := fun h => hpq (Prod.ext (Fin.ext hi) h)
      refine le_trans ?_ (norm_le_pi_norm (x p - x q) j)
      rw [Pi.sub_apply,hpj,hpj,Int.norm_eq_abs]
      have hm' : 16*(s:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast hm
      have h2 : |((2*m:ℤ):ℝ)| = 2*|(m:ℝ)| := by push_cast; rw [abs_mul,abs_two]
      rcases hp : p.2 with _ | _ <;> rcases hq : q.2 with _ | _
      · exact absurd (hp.trans hq.symm) hr
      · simp only [Bool.false_eq_true,ite_false,ite_true,zero_sub,Int.cast_neg,abs_neg]
        rw [h2]
        linarith only [hm']
      · simp only [Bool.false_eq_true,ite_false,ite_true,sub_zero]
        rw [h2]
        linarith only [hm']
      · exact absurd (hp.trans hq.symm) hr
    · refine le_trans ?_ (height_le_norm (x p - x q))
      rw [Pi.sub_apply,hp0,hp0]
      push_cast
      rcases lt_or_gt_of_ne hi with h | h
      · have h' : (place a b p.1 : ℝ) + 32*s ≤ place a b q.1 := by exact_mod_cast place_gap ha hb h
        rw [abs_sub_comm]
        exact le_trans (by linarith only [h']) (le_abs_self _)
      · have h' : (place a b q.1 : ℝ) + 32*s ≤ place a b p.1 := by exact_mod_cast place_gap ha hb h
        exact le_trans (by linarith only [h']) (le_abs_self _)
  have hfar (p : Fin (2*k) × Bool) : Far s (x p) H := by
    refine Far.mul ⟨hw,B,hwd,fun u hu => ?_⟩
      ⟨hw.comp (continuous_shift _),B.image (fun u => lift e + u),
        fun σ τ he => hwd fun u hu => he _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩),fun q hq => ?_⟩
    · refine le_trans ?_ (height_le_norm _)
      rw [Pi.sub_apply,hp0,hB u hu]
      have h' : 16*(s:ℝ) ≤ place a b p.1 := by exact_mod_cast place_height ha hb p.1
      push_cast
      rw [zero_sub,abs_neg]
      exact le_trans (by linarith only [h',hs₀]) (le_abs_self _)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
      refine le_trans ?_ (height_le_norm _)
      rw [Pi.sub_apply,hp0,Pi.add_apply,hB u hu]
      have h' : (place a b p.1 : ℝ) + 16*s ≤ ((2*k*(a+b):ℕ):ℝ) := by
        exact_mod_cast place_end ha hb p.1.isLt
      have h₁ : (lift e 0 : ℤ) = ((2*k*(a+b):ℕ):ℤ) := by simp only [lift,Pi.single_eq_same,e]
      rw [h₁,add_zero]
      push_cast at h' ⊢
      exact le_trans (by linarith only [h',hs₀]) (le_abs_self _)
  have hZc (p) : Continuous (Z p) := by
    rcases p with ⟨i,_ | _⟩
    · exact part_continuous hF i
    · exact (part_continuous hF i).comp (reflection_continuous j 0)
  have hZd (p) : DependsOn (Z p) (box s : Set Site) := by
    rcases p with ⟨i,_ | _⟩
    · exact part_depends hd i
    · exact turned_depends (part_depends hd i)
  have hZp (p) : prediction (Z p) s = prediction F s := by
    rcases p with ⟨i,_ | _⟩
    · exact part_prediction F i s
    · exact (turned_prediction j _ s).trans (part_prediction F i s)
  have h := hC _ s hs x Z H (K^4) hsep hZc hZd hfar hH hHK
  simp only [hZp,Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool] at h
  rw [← pow_mul,mul_comm 2 (2*k)]
  refine le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun σ => ?_))) h
  have hcopy (i : ℕ) : part F i (shift (lift (place a b i)) (reflection j m σ)) =
      turned j (part F i) (shift (site j m a b i true) σ) := by
    refine congrArg (part F i) (funext fun u => congrArg σ (funext fun l => ?_))
    by_cases hl : l = j
    · subst hl
      rw [mirror_apply,Pi.add_apply,Pi.add_apply,mirror_apply,hxj]
      simp [lift,hj]
      ring
    · rw [show mirror j m (lift (place a b i) + u) l = _ from Function.update_of_ne hl _ _,
        Pi.add_apply,Pi.add_apply,show mirror j 0 u l = u l from Function.update_of_ne hl _ _]
      simp [site,hl]
  have hend : v (shift (lift e) (reflection j m σ)) = v (reflection j m (shift (lift e) σ)) := by
    refine congrArg v (funext fun u => congrArg σ (funext fun l => ?_))
    by_cases hl : l = j
    · subst hl
      rw [mirror_apply,Pi.add_apply,Pi.add_apply,mirror_apply]
      simp [lift,hj]
    · rw [show mirror j m (lift e + u) l = _ from Function.update_of_ne hl _ _,
        Pi.add_apply,Pi.add_apply,show mirror j m u l = u l from Function.update_of_ne hl _ _]
  have hprod : (∏ p : Fin (2*k) × Bool, Z p (shift (x p) σ)) =
      (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
        ∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) (reflection j m σ)) := by
    rw [Fintype.prod_prod_type,Finset.prod_range,Finset.prod_range,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool,hcopy,mul_comm]
    simp only [Z,x,site,Bool.false_eq_true,ite_false,ite_true,add_zero]
  change Φ σ * Φ (reflection j m σ) = _
  simp only [Φ,hprod,H,w]
  rw [show v (shift (lift (2*k*(a+b))) (reflection j m σ)) = _ from hend]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
