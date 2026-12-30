module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Plane.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Result
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lateral average of the zero field reading of a cell. Its covariance
with every time translate is bounded below by a constant times one plus
its mean square size, uniformly in the size of the cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Slab (turn Half reading_lower size)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (along)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s n m : ℕ} {t : Fin 3} {X Y : C(Ω,ℝ)} {l : ℤ}

/-- Centring and lateral average as one linear map. -/
@[expose] noncomputable def flat (ν : ProbabilityMeasure Ω) (t : Fin 3) (s n : ℕ) : C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ) where
  toFun X := lateral t s n (centre ν X)
  map_add' X Y := by rw [centre_add,lateral_add]
  map_smul' a X := by rw [centre_smul,lateral_smul]; rfl

theorem flat_apply (ν : ProbabilityMeasure Ω) (t : Fin 3) (s n : ℕ) (X : C(Ω,ℝ)) : flat ν t s n X = lateral t s n (centre ν X) := rfl

theorem flat_move (hν : IsFreeBoundaryState betaChi ν) (t : Fin 3) (s n : ℕ) (a : Site) (X : C(Ω,ℝ)) :
    flat ν t s n (X.comp (Slab.move a)) = (flat ν t s n X).comp (Slab.move a) := by
  rw [flat_apply,centre_move hν,lateral_move,flat_apply]

/-- A class of readings kept by sums, multiples and moves without time part. -/
private structure Kept (t : Fin 3) (K : C(Ω,ℝ) → Prop) : Prop where
  const : ∀ c : ℝ, K (ContinuousMap.const Ω c)
  add : ∀ X Y, K X → K Y → K (X+Y)
  smul : ∀ (a : ℝ) X, K X → K (a•X)
  move : ∀ (a : Site) X, a t = 0 → K X → K (X.comp (Slab.move a))

private theorem Kept.sum {K : C(Ω,ℝ) → Prop} (h : Kept t K) {I : Type*} (S : Finset I) {F : I → C(Ω,ℝ)} (hF : ∀ i ∈ S, K (F i)) :
    K (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h₀ := h.const 0
    rw [sum_empty]
    exact h₀
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact h.add _ _ (hF i (mem_insert_self ..)) (ih fun j hj => hF j (mem_insert_of_mem hj))

private theorem Kept.flat {K : C(Ω,ℝ) → Prop} (h : Kept t K) (hX : K X) (s n : ℕ) : K (flat ν t s n X) := by
  have hc : K (centre ν X) := by
    have he : centre ν X = X + (-1:ℝ) • ContinuousMap.const Ω (∫ σ, X σ ∂ν.toMeasure) := by
      rw [centre,neg_one_smul,sub_eq_add_neg]
    rw [he]
    exact h.add _ _ hX (h.smul _ _ (h.const _))
  refine h.smul _ _ (h.sum _ fun p _ => h.move _ _ ?_ hc)
  unfold sideways
  fin_cases t <;> simp

private theorem kept_half (t : Fin 3) : Kept t (Half t) := by
  refine ⟨fun c => ⟨∅,by simp,fun _ _ _ => rfl⟩,?_,?_,?_⟩
  · rintro X Y ⟨F,hF,hX⟩ ⟨G,hG,hY⟩
    classical
    exact ⟨F ∪ G,fun x hx => (mem_union.mp hx).elim (hF x) (hG x),fun σ τ h => congrArg₂ (· + ·)
      (hX fun x hx => h x (mem_union_left _ hx)) (hY fun x hx => h x (mem_union_right _ hx))⟩
  · rintro a X ⟨F,hF,hX⟩
    exact ⟨F,hF,fun σ τ h => congrArg (a * ·) (hX h)⟩
  · rintro a X ha ⟨F,hF,hX⟩
    refine ⟨move a F,fun x hx => ?_,fun σ τ h => hX fun x hx => h _ (mem_coe.mpr ((mem_move a x).mpr hx))⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ a t + y t
    rw [ha,zero_add]
    exact hF y hy

/-- Evenness under the reflection of the times from 0 to l. -/
private def Even (t : Fin 3) (l : ℤ) (X : C(Ω,ℝ)) : Prop := ∀ σ, X (turn t (Slab.move (along t l) σ)) = X σ

private theorem kept_even (t : Fin 3) (l : ℤ) : Kept t (Even t l) := by
  refine ⟨fun c σ => rfl,fun X Y hX hY σ => congrArg₂ (· + ·) (hX σ) (hY σ),fun a X hX σ => congrArg (a * ·) (hX σ),
    fun a X ha hX σ => ?_⟩
  refine Eq.trans (congrArg X ?_) (hX (Slab.move a σ))
  funext x
  change σ (along t l + axisReflection t 0 (a+x)) = σ (a + (along t l + axisReflection t 0 x))
  refine congrArg σ (funext fun i => ?_)
  by_cases hi : i = t
  · subst hi
    simp only [Pi.add_apply,axisReflection,Function.update_self,ha]
    ring
  · simp only [Pi.add_apply,axisReflection,Function.update_of_ne hi]
    ring

private theorem half_of_reads {F : Finset Site} (hF : DependsOn X (F : Set Site)) (hA : DependsOn X {x : Site | 0 ≤ x t}) : Half t X := by
  classical
  refine ⟨F.filter fun x => 0 ≤ x t,fun x hx => (mem_filter.mp hx).2,fun σ τ h => ?_⟩
  let ρ : Ω := fun x => if 0 ≤ x t then σ x else τ x
  refine (hA (y := ρ) fun x hx => (ite_eq_left (show 0 ≤ x t from hx)).symm).trans (hF fun x hx => ?_)
  by_cases hx' : 0 ≤ x t
  · exact (ite_eq_left hx').trans (h x (mem_coe.mpr (mem_filter.mpr ⟨hx,hx'⟩)))
  · exact ite_eq_right hx'

theorem cap_half (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) (hl : 0 ≤ l) : Half t (cap ν t s l) := by
  classical
  have hv (u v : Bool) : Half t (volume t s 0 l u v) :=
    half_of_reads (logZ_reads _) (DependsOn.mono (s := {x : Site | 0 ≤ x t ∧ x t ≤ l}) (fun _ hx => hx.1) (volume_reads t s 0 l u v))
  have hp (τ : ℤ) (hτ : 0 ≤ τ) (u v : Bool) : Half t (plate ν t s τ u v) := by
    refine half_of_reads (F := neighborhood (sheet t s τ u v)) (fun σ σ' h => ?_) ((plate_reads ν t s τ u v).mono fun x hx => hτ.trans (Eq.ge hx))
    have h₁ := loglaw_reads ν (sheet t s τ u v) fun x hx => h x (mem_coe.mpr (subset_neighborhood _ hx))
    have h₂ (e : Site × Fin 3) (he : e ∈ (incidentBonds (sheet t s τ u v)).filter fun e => e.2 ≠ t) : coupling e σ = coupling e σ' := by
      have h₃ := endpoints_mem (mem_filter.mp he).1
      change inner ℝ (σ e.1).val (σ (target e)).val = inner ℝ (σ' e.1).val (σ' (target e)).val
      rw [h _ (mem_coe.mpr h₃.1),h _ (mem_coe.mpr h₃.2)]
    simp only [plate,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,h₁,sum_congr rfl h₂]
  have k := kept_half t
  have sec (e : Bool → Bool → C(Ω,ℝ)) (he : ∀ u v, Half t (e u v)) : Half t (second e) := by
    have h : second e = e true true + (-1:ℝ) • e false true + (-1:ℝ) • e true false + e false false := by
      unfold second
      module
    rw [h]
    exact k.add _ _ (k.add _ _ (k.add _ _ (he ..) (k.smul _ _ (he ..))) (k.smul _ _ (he ..))) (he ..)
  exact k.add _ _ (sec _ hv) (k.smul _ _ (k.add _ _ (sec _ (hp 0 le_rfl)) (sec _ (hp l hl))))

private theorem side_time (t : Fin 3) (q : Place m) : q.side t t = 0 := site_time ..

/-- Slab reading averaged over the lateral positions of the cell. -/
@[expose] noncomputable def slab (ν : ProbabilityMeasure Ω) (t : Fin 3) (m : ℕ) (l : ℤ) : C(Ω,ℝ) :=
  (Fintype.card (Place m) : ℝ)⁻¹ • ∑ q : Place m, (cap ν t (2*m+1) l).comp (Slab.move (q.side t))

/-- The lower bound at every shift in time. All large windows are allowed. -/
theorem slab_lower (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ t : Fin 3, ∀ᶠ n : ℕ in atTop, ∀ h : ℤ,
    -(C * (1 + size ν (flat ν t (2*m+1) n (readingMap m)))) ≤
      ∫ σ, flat ν t (2*m+1) n (readingMap m) σ * flat ν t (2*m+1) n (readingMap m) (Slab.move (along t h) σ) ∂ν.toMeasure := by
  obtain ⟨C₁,hC₁,h₁⟩ := cap_small hν
  obtain ⟨C₂,hC₂,h₂⟩ := reading_small hν
  let E := C₁+C₂
  have hE : 0 ≤ E := add_nonneg hC₁ hC₂
  refine ⟨10^10*(E*(1+E)),by positivity,?_⟩
  have hs : Tendsto (fun m : ℕ => 2*m+1) atTop atTop := tendsto_atTop_mono (fun m => (by omega : m ≤ 2*m+1)) tendsto_id
  filter_upwards [hs.eventually h₁,h₂,eventually_ge_atTop 1] with m k₁ k₂ hm t
  let s := 2*m+1
  let N : ℝ := Fintype.card (Place m)
  have hN : 0 < N := place_pos m
  have glue (a b : ℕ) (ha : s ≤ a) (hb : s ≤ b) (hab : a+b ≤ 8*s) :
      Small ν t s E (slab ν t m (a+b : ℕ) - slab ν t m a - (slab ν t m b).comp (Slab.move (along t a))) := by
    have p (q : Place m) := ((k₁ t a b ha hb hab).comp_move hν (q.side t)).smul N⁻¹
    refine Eq.mp (congrArg (Small ν t s _) ?_) ((Small.sum univ fun q _ => p q).mono (D := E) ?_)
    · rw [← smul_sum]
      simp only [slab,ContinuousMap.sub_comp,ContinuousMap.smul_comp,sum_sub_distrib,smul_sub]
      push_cast
      refine congrArg _ (congrArg (N⁻¹ • ·) ?_)
      ext σ
      simp only [ContinuousMap.sum_apply,ContinuousMap.comp_apply]
      refine sum_congr rfl fun q _ => ?_
      rw [Slab.move_move,Slab.move_move,add_comm (q.side t)]
    · rw [sum_const,card_univ,nsmul_eq_mul,abs_of_pos (by positivity),← mul_assoc]
      change N * N⁻¹ * C₁ ≤ E
      rw [mul_inv_cancel₀ hN.ne',one_mul]
      exact le_add_of_nonneg_right hC₂
  have hall : ∀ᶠ n in atTop, ∀ a ∈ range (8*s+1), ∀ b ∈ range (8*s+1), s ≤ a → s ≤ b → a+b ≤ 8*s →
      size ν (flat ν t s n (slab ν t m (a+b : ℕ) - slab ν t m a - (slab ν t m b).comp (Slab.move (along t a)))) ≤ E := by
    rw [eventually_all_finset]
    intro a _
    rw [eventually_all_finset]
    intro b _
    by_cases h : s ≤ a ∧ s ≤ b ∧ a+b ≤ 8*s
    · exact Filter.Eventually.mono (glue a b h.1 h.2.1 h.2.2) fun n hn _ _ _ => hn
    · exact .of_forall fun n h₁ h₂ h₃ => absurd ⟨h₁,h₂,h₃⟩ h
  have near : Small ν t s E (readingMap m - ∑ q : Place m, N⁻¹ • (slab ν t m s).comp (Slab.move (along t (q.base t)))) := by
    have k := (k₂ t).mono (D := E) (le_add_of_nonneg_left hC₁)
    have e := separate (m := m) t fun p y => ((cap ν t s (s:ℕ)).comp (Slab.move (along t p))).comp (Slab.move y)
    rw [e] at k
    refine Eq.mp (congrArg (fun Y => Small ν t s E (readingMap m - Y)) (sum_congr rfl fun q _ => congrArg (N⁻¹ • ·) ?_)) k
    rw [slab,ContinuousMap.smul_comp]
    refine congrArg (N⁻¹ • ·) ?_
    ext σ
    simp only [ContinuousMap.sum_apply,ContinuousMap.comp_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [Slab.move_move,Slab.move_move,add_comm (r.side t)]
  filter_upwards [hall,near] with n hn hx h
  let X := flat ν t s n (readingMap m)
  let F (l : ℕ) := flat ν t s n (slab ν t m l)
  have hsize : 0 ≤ size ν X := Real.sqrt_nonneg _
  have key := reading_lower (t := t) (s := s) (E := E) (F := F) hν (by omega)
    (fun l _ _ => (kept_half t).flat ((kept_half t).smul _ _ ((kept_half t).sum _ fun q _ => (kept_half t).move _ _ (side_time t q)
      (cap_half ν t s (Int.natCast_nonneg l)))) s n)
    (fun l _ _ => (kept_even t l).flat ((kept_even t l).smul _ _ ((kept_even t l).sum _ fun q _ => (kept_even t l).move _ _ (side_time t q)
      (cap_turn hν t s l))) s n)
    (fun a b ha hb hab => by
      have := hn a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) ha hb hab
      rwa [map_sub,map_sub,flat_move hν] at this)
    (I := Place m) (w := fun _ => N⁻¹) (p := fun q => q.base t) (b := -(4*m+1:ℤ)) (fun _ => by positivity)
    (by rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ hN.ne') (fun q => base_range q t) (X := X)
    (by
      have : size ν (flat ν t s n (readingMap m - ∑ q : Place m, N⁻¹ • (slab ν t m s).comp (Slab.move (along t (q.base t))))) ≤ E := hx
      simp only [map_sub,map_sum,map_smul,flat_move hν] at this
      exact this) h
  refine le_trans (neg_le_neg ?_) key
  have : E * (size ν X + E) ≤ E*(1+E) * (1 + size ν X) := by
    have h₁ : 0 ≤ E * size ν X := mul_nonneg hE hsize
    nlinarith only [h₁,mul_nonneg hE h₁,hE,hsize]
  calc
    _ ≤ 10^10 * (E*(1+E) * (1 + size ν X)) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
