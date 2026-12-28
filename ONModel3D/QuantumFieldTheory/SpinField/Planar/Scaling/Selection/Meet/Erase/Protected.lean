module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Test
import Mathlib.Tactic.Positivity

/-! A finite exterior estimate implies unweighted L² time decay
up to the explicit erasure error of the protected sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open Reference Reading Reading.Orbit UniqueCFT.Report Finset Filter
open scoped Classical Topology

def protectedSites (V D : Finset Site) := univ.filter (fun i : ↥V => i.val ∈ D)

theorem protected_card (V D : Finset Site) : (protectedSites V D).card ≤ D.card :=
  card_le_card_of_injOn Subtype.val (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ he => Subtype.ext he)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} (hk : K.push q = q)
    {S V U D : Finset Site} {n : ℕ} {κ ε : ℝ}

/-- The exterior may be an arbitrarily large finite set. -/
def Outside (U D : Finset Site) (ε : ℝ) : Prop :=
  ∀ V, U ⊆ V → ∀ a : (↥V → A) → ℝ, Reads (protectedSites V U) a →
    (marginal hk V).mean a = 0 → ∀ G, Reads (protectedSites V D)ᶜ G →
      |(marginal hk V).mean (fun x => a x * G x)| ≤
        ε * size (marginal hk V) a * size (marginal hk V) G

theorem protected_reads (h : U ⊆ V) (a : (↥U → A) → ℝ) :
    Reads (protectedSites V U) (center (marginal hk V) (a ∘ Reading.project h)) := by
  intro x y he
  have hu : Reading.project h x = Reading.project h y := by
    funext i
    exact he ⟨i.val,h i.property⟩ (mem_filter.mpr ⟨mem_univ _,i.property⟩)
  rw [center,center,Function.comp_apply,Function.comp_apply,hu]

theorem finite (h : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ < 1)
    (hε : 0 ≤ ε) (he : Outside hk U D ε) (a : (↥U → A) → ℝ) (S : Finset Site) (n : ℕ) :
    ‖(source hk).localize S (centered hk (n+1) ((Hilbert.tests q).expand U a))‖ ≤
      (Real.exp (D.card * ((1-κ)^n * κ⁻¹)) - 1 + ε) *
        ‖(Hilbert.tests q).expand U a‖ := by
  let V := inputs K S n ∪ U
  let hV : U ⊆ V := subset_union_right
  let hs : inputs K S n ⊆ V := subset_union_left
  let p := marginal hk V
  let f := a ∘ Reading.project hV
  let J := protectedSites V D
  have hb := box_bound hk h hf hκ hu hs J (center p f) hε
    (he V hV _ (protected_reads hk hV a) (center_zero _ _))
  rw [expand_center] at hb
  rw [(Hilbert.tests q).expand_refine hV]
  have hz := sub_pos.mpr hu
  refine hb.trans (mul_le_mul ?_ ?_ (size_nonneg _ _) ?_)
  · refine add_le_add (sub_le_sub ?_ le_rfl) le_rfl
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast protected_card V D) (by positivity))
  · exact (center_le p f).trans_eq (expand_size hk V f)
  exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) hε

theorem estimate (h : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ < 1)
    (hε : 0 ≤ ε) (he : Outside hk U D ε) (a : (↥U → A) → ℝ) (n : ℕ) :
    ‖centered hk (n+1) ((Hilbert.tests q).expand U a)‖ ≤
      (Real.exp (D.card * ((1-κ)^n * κ⁻¹)) - 1 + ε) *
        ‖(Hilbert.tests q).expand U a‖ := by
  have hm : centered hk (n+1) ((Hilbert.tests q).expand U a) ∈ core hk :=
    (core hk).sub_mem (Submodule.subset_span ⟨n+1,U,a,rfl⟩) ((core hk).smul_mem _ (one_mem hk))
  exact le_of_tendsto (converge hk hm).norm
    (Eventually.of_forall fun j => finite hk h hf hκ hu hε he a (cubes.box j) n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
