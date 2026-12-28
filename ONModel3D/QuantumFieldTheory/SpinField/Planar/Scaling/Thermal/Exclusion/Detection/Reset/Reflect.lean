module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Reset.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Marginal

/-! Reflect the full components through the two active labels. An
exterior merger of these labels is allowed. No full component meeting
one of the labels can contain an inactive observation site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Reset

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample rim signed record labels label_eq restrict)
open Colour (Leg)
open Wall (Detector)
open XY.Current (internalBonds mem_internal)
open Stress.Fixed.Gap.Arm (BondState connected)
open Stress.Fixed.Gap.Arm.Band (refl symm trans)
open scoped Classical Topology

variable {A Λ : Finset Site} {w : BondState A} {ω : Sample} {σ : SpinConfiguration 2}
  {x y z : Site} {k : Leg} {i : Fin 2} {t : ℝ} {n : ℕ}

open Stress.Fixed.Gap.Arm.Band (subtable preserve)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Delete.Single (Reflection)
open NonGaussian (betaChi)

private theorem lift (ha : A ⊆ Λ) {v : BondState Λ}
    (h : connected (subtable ha v) i x y) : connected v i x y := by
  refine Relation.EqvGen.mono ?_ x y h
  rintro a b ⟨f,hf,rfl,rfl⟩
  exact ⟨⟨f.val,XY.Current.internal_mono ha f.property⟩,hf,rfl,rfl⟩

private theorem global_hit (ha : A ⊆ Λ) {v : BondState Λ} (hx : x ∈ A)
    (hy : Hit (subtable ha v) i y) (he : connected v i x y) :
    Hit (subtable ha v) i x := by
  by_contra hn
  let P (x : Site) := x ∈ A ∧ ¬ Hit (subtable ha v) i x
  have step (f : ↥(internalBonds Λ)) (hf : v i f = true) :
      P f.val.1 ↔ P (target f.val) := by
    have local_edge (hu : f.val.1 ∈ A) (hv : target f.val ∈ A) :
        connected (subtable ha v) i f.val.1 (target f.val) :=
      .rel _ _ ⟨⟨f.val,mem_internal.mpr ⟨hu,hv⟩⟩,hf,rfl,rfl⟩
    constructor
    · rintro ⟨hu,hu'⟩
      have hv : target f.val ∈ A := by
        by_contra h
        exact hu' ⟨_,⟨hu,f.val,.inl ⟨rfl,h⟩⟩,refl ..⟩
      exact ⟨hv,fun h => hu' (h.of_connected (local_edge hu hv))⟩
    · rintro ⟨hv,hv'⟩
      have hu : f.val.1 ∈ A := by
        by_contra h
        exact hv' ⟨_,⟨hv,f.val,.inr ⟨rfl,h⟩⟩,refl ..⟩
      exact ⟨hu,fun h => hv' (h.of_connected (symm (local_edge hu hv)))⟩
  exact ((preserve (P := P) step he).mp ⟨hx,hn⟩).2 hy

def mask (w : BondState A) (i : Fin 2) (x y : Site) (b : Bool × Bool) (z : Site) : Bool :=
  if connected w i z x then b.1 else if connected w i z y then b.2 else true

theorem mask_eq (h : connected w i x y) (u v : Site) (b : Bool × Bool) :
    mask w i u v b x = mask w i u v b y := by
  have he (z : Site) : connected w i x z ↔ connected w i y z :=
    ⟨fun hh => trans (symm h) hh,trans h⟩
  simp only [mask,he]

def choice (σ : SpinConfiguration 2) (k : Leg) (x : Site) : Bool :=
  if signed k x σ then false else true

private theorem chosen (σ : SpinConfiguration 2) (k : Leg) (x : Site) :
    (σ x).val k.1 * sign (choice σ k x) =
      (if k.2 then -|(σ x).val k.1| else |(σ x).val k.1|) := by
  cases h : k.2
  · by_cases hx : (σ x).val k.1 < 0
    · simp [choice,signed,h,hx,sign,abs_of_neg hx]
    · simp [choice,signed,h,hx,sign,abs_of_nonneg (not_lt.mp hx)]
  · by_cases hx : 0 < (σ x).val k.1
    · simp [choice,signed,h,hx,sign,abs_of_pos hx]
    · simp [choice,signed,h,hx,sign,abs_of_nonpos (not_lt.mp hx)]

theorem assign (ha : A ⊆ Λ) (hs : sites t n ⊆ A) {v : BondState Λ}
    (hx : Hit (subtable ha v) k.1 x) (hy : Hit (subtable ha v) k.1 y)
    (hc : ∀ z ∈ sites t n, Hit (subtable ha v) k.1 z →
      connected (subtable ha v) k.1 z x ∨ connected (subtable ha v) k.1 z y)
    (hw : Delete.Single.likelihood (fun _ => betaChi) v σ ≠ 0)
    {τ : SpinConfiguration 2}
    (hf : Reflection Λ k.1 (mask v k.1 x y (choice σ k x, choice σ k y)) σ τ)
    (D : Detector) : score D k t n (subtable ha v) σ = D.read t n τ := by
  refine score_eq ?_ D
  intro z hz j
  rw [hf z (ha (hs hz))]
  by_cases hj : j = k.1
  · subst j
    rw [ite_eq_left rfl]
    by_cases hh : Hit (subtable ha v) k.1 z
    · have he (u : Site) (hu : connected v k.1 z u) : choice σ k z = choice σ k u := by
        unfold choice
        exact if_congr (Delete.Single.linked_sign (k := k) hw hu) rfl rfl
      have hm : mask v k.1 x y (choice σ k x, choice σ k y) z = choice σ k z := by
        by_cases h : connected v k.1 z x
        · simp [mask,h,he x h]
        · have h' := lift ha ((hc z hz hh).resolve_left (fun hx => h (lift ha hx)))
          simp [mask,h,h',he y h']
      rw [hm,chosen,force,ite_eq_left ⟨rfl,hh⟩]
    · have h₁ : ¬ connected v k.1 z x := fun h => hh (global_hit ha (hs hz) hx h)
      have h₂ : ¬ connected v k.1 z y := fun h => hh (global_hit ha (hs hz) hy h)
      simp [force,hh,mask,h₁,h₂,sign]
  · simp [force,hj]


open LayerBridge.Twist (average graphWeight continuous_graphWeight graphWeight_pos)
open Delete.Single (read continuous_read read_average field mean coord_flip)
open Stress.Fixed.Gap.Arm (kernel kernel_nonneg continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored (flip flip_preserving continuous_flip)

def reflect (v : BondState Λ) (i : Fin 2) (x y : Site) (b : Bool × Bool) :=
  flip (id : ↥Λ → ↥Λ) (fun z => mask v i x y b z.val)

theorem reflection (v : BondState Λ) (i : Fin 2) (x y : Site) (b : Bool × Bool)
    (a : ↥Λ → Circle) :
    Reflection Λ i (mask v i x y b) (read i a) (read i (reflect v i x y b a)) :=
  fun z hz j => coord_flip id (fun z => mask v i x y b z.val) a ⟨z,hz⟩ i j

def density (v : BondState Λ) (i : Fin 2) (a : ↥Λ → Circle) :=
  kernel v (read i a) * field Λ (fun _ => betaChi) a

theorem continuous_density (v : BondState Λ) (i : Fin 2) : Continuous (density v i) :=
  ((continuous_kernel v).comp (continuous_read Λ i)).mul (continuous_graphWeight _ _ _)

theorem density_nonneg (v : BondState Λ) (i : Fin 2) (a : ↥Λ → Circle) :
    0 ≤ density v i a :=
  mul_nonneg (kernel_nonneg ..) (graphWeight_pos ..).le

private theorem energy (i : Fin 2) (a : ↥Λ → Circle) :
    field Λ (fun _ => betaChi) a =
      Delete.Single.weight (fun _ => betaChi) Λ (read i a) := by
  rw [Delete.Single.field, graphWeight, Real.exp_sum, Delete.Single.weight, ← Finset.prod_coe_sort (internalBonds Λ)]
  exact Finset.prod_congr rfl fun e _ => (Delete.Single.energy_read (fun _ => betaChi) a i e).symm

theorem density_reflect (v : BondState Λ) (i : Fin 2) (x y : Site) (b : Bool × Bool)
    (a : ↥Λ → Circle) :
    density v i (reflect v i x y b a) = density v i a := by
  let J : LatticeBond → ℝ := fun _ => betaChi
  let τ := read i (reflect v i x y b a)
  let σ := read i a
  have hf := reflection v i x y b a
  rw [density, density, energy i, energy i]
  change Delete.Single.likelihood J v τ * Delete.Single.weight J Λ τ =
    Delete.Single.likelihood J v σ * Delete.Single.weight J Λ σ
  rw [Delete.Single.product, Delete.Single.product]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun e _ => ?_
  cases hb : v j e
  · rw [Delete.Single.closed, Delete.Single.closed, hf.value_abs e.property]
  · refine congrArg (Delete.Single.factor true _) (hf.value_eq e.property j ?_)
    intro hji
    subst j
    exact mask_eq (.rel _ _ ⟨e,hb,rfl,rfl⟩) _ _ _

theorem integral_four (v : BondState Λ) (i : Fin 2) (x y : Site)
    {F : (↥Λ → Circle) → ℝ} (hc : Continuous F) :
    (∫ a, ∑ b, F (reflect v i x y b a) ∂XY.product ↥Λ) =
      4 * ∫ a, F a ∂XY.product ↥Λ := by
  have he (b) : (∫ a, F (reflect v i x y b a) ∂XY.product ↥Λ) =
      ∫ a, F a ∂XY.product ↥Λ := by
    have hp : MeasurePreserving (reflect v i x y b) (XY.product ↥Λ) (XY.product ↥Λ) :=
      flip_preserving _ _
    rw [← integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,hp.map_eq]
  have hi (b) : Integrable (fun a => F (reflect v i x y b a)) (XY.product ↥Λ) :=
    (hc.comp (continuous_flip _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun b _ => hi b)]
  simp only [he,Finset.sum_const,Finset.card_univ,show Fintype.card (Bool × Bool) = 4 by decide,
    nsmul_eq_mul,Nat.cast_ofNat]

end Reset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
