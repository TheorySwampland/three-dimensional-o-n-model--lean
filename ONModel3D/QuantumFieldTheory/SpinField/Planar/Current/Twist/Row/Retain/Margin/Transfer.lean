module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Margin

/-! Transport ordered labels from a free volume with zero exterior radii
to the intact panel of an arbitrary graph. Coincident labels are counted
with multiplicity by the same two sums on both graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

open NonGaussian Bridge Bridge.Sector
open Bridge.Prediction (restrictRadii restrict_nonneg)
open Bridge.Chain (flat flat_sum)
open Bridge.Chain.Projection (power)
open LeeYang.Collision (double)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} {g : Bridge.Graph I E} {q : I → ℝ}
    {P : Site → I} {Z Λ : Finset Site} {D : Finset ↥Λ}
    {p n : ↥Λ → ℕ} {r s : I → ℕ}

local notation "G" => freeGraph betaChi_pos.le Λ
local notation "R" => restrictRadii Λ Z
local notation "f" => (fun i : ↥Λ => P i.val)

structure Transfer (g : Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (Z : Finset Site) {Λ : Finset Site} (D : Finset ↥Λ) : Prop where
  inside : Inside g P Z
  inj : Set.InjOn P Z
  clean : ∀ x ∈ Z, q (P x) = 1
  sub : Z ⊆ Λ
  panel : ∀ i ∈ D, i.val ∈ Z

theorem Transfer.injective (h : Transfer g q P Z D) : Set.InjOn f D :=
  fun i hi j hj he => Subtype.ext (h.inj (h.panel i hi) (h.panel j hj) he)

variable [Fintype I]

def Aligned (q : I → ℝ) (P : Site → I) (hs : Z ⊆ Λ) (p : ↥Λ → ℕ) (r : I → ℕ) : Prop :=
  ratePower (Real.sqrt ∘ R) p = 1 ∧ ratePower (Real.sqrt ∘ q) r = 1 ∧
    ∃ χ : XY.Charge ↥Z,
      (∀ z : ↥Λ → Circle, χ (fun x => z ⟨x.val,hs x.property⟩) = monomial evaluation p z) ∧
      (∀ z : I → Circle, χ (fun x => z (P x.val)) = monomial evaluation r z)

variable {hs : Z ⊆ Λ}

theorem Aligned.empty (q : I → ℝ) (P : Site → I) (hs : Z ⊆ Λ) :
    Aligned q P hs 0 0 := by
  refine ⟨by simp [ratePower], by simp [ratePower], 1, ?_, ?_⟩
  · intro z
    rw [monomial_zero]
    rfl
  intro z
  rw [monomial_zero]
  rfl

theorem Aligned.add (hp : Aligned q P hs p r) (hn : Aligned q P hs n s) :
    Aligned q P hs (p+n) (r+s) := by
  have hm {J : Type} [Fintype J] (a : J → ℝ) (u v : J → ℕ) :
      ratePower a (u+v) = ratePower a u * ratePower a v := by
    simp only [ratePower, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  obtain ⟨h₁,h₂,χ,ha,hb⟩ := hp
  obtain ⟨h₃,h₄,ψ,hc,hd⟩ := hn
  refine ⟨by rw [hm,h₁,h₃,mul_one],by rw [hm,h₂,h₄,mul_one],χ*ψ,?_,?_⟩
  · intro z
    rw [monomial_mul]
    exact congrArg₂ (· * ·) (ha z) (hc z)
  intro z
  rw [monomial_mul]
  exact congrArg₂ (· * ·) (hb z) (hd z)

theorem Transfer.residual [Fintype E] (h : Transfer g q P Z D)
    (hp : Aligned q P h.sub p r) (hn : Aligned q P h.sub n s) :
    Sector.residual G R p n ≤ Sector.residual g q r s := by
  obtain ⟨h₁,h₂,χ,ha,hb⟩ := hp
  obtain ⟨h₃,h₄,ψ,hc,hd⟩ := hn
  simp only [residual_eq, h₁, h₂, h₃, h₄, one_mul]
  exact h.inside.charge h.inj h.clean h.sub (χ/ψ) _ _
    (fun z => congrArg₂ (· / ·) (ha z) (hc z)) (fun z => congrArg₂ (· / ·) (hb z) (hd z))

variable [DecidableEq I]

theorem Transfer.single (h : Transfer g q P Z D) {a : ↥Λ} (ha : a ∈ D) :
    Aligned q P h.sub (Pi.single a 1) (Pi.single (P a.val) 1) := by
  have he : R a = 1 := ite_eq_left (h.panel a ha)
  refine ⟨?_, ?_, evaluation ⟨a.val,h.panel a ha⟩, ?_, ?_⟩
  · rw [ratePower_single, Function.comp_apply, he, Real.sqrt_one]
  · rw [ratePower_single, Function.comp_apply, h.clean _ (h.panel a ha), Real.sqrt_one]
  · intro z
    rw [monomial_single, pow_one]
    rfl
  intro z
  rw [monomial_single, pow_one]
  rfl

theorem Transfer.sum (h : Transfer g q P Z D) (k : ℕ)
    {F : (↥Λ → ℕ) → ℝ} {H : (I → ℕ) → ℝ}
    (hf : ∀ p r, Aligned q P h.sub p r → F p ≤ H r) :
    labelSum (flat D) k F ≤ labelSum (flat (D.image f)) k H := by
  induction k generalizing F H with
  | zero => exact hf _ _ (Aligned.empty ..)
  | succ k ih =>
    rw [labelSum_succ, labelSum_succ, flat_sum, flat_sum, Finset.sum_image h.injective]
    refine Finset.sum_le_sum fun a ha => ih ?_
    exact fun p r hp => hf _ _ (hp.add (h.single ha))

variable [Fintype E]

theorem Transfer.family (h : Transfer g q P Z D) (k : ℕ) :
    power G (flat D) R k ≤ power g (flat (D.image f)) q k := by
  unfold power Chain.family Chain.raw
  exact div_le_div_of_nonneg_right
    (h.sum k fun _ _ hp => h.sum k fun _ _ hn => h.residual hp hn) (by positivity)

theorem Transfer.paired (h : Transfer g q P Z D) (k : ℕ) :
    double (power G (flat D) R) k ≤ double (power g (flat (D.image f)) q) k := by
  unfold double
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul (h.family i) (h.family (k-i)) ?_ ?_) (by positivity))
    (by positivity)
  · exact Chain.family_nonneg G (Chain.flat_nonneg D) _ _
  exact Chain.family_nonneg g (Chain.flat_nonneg _) _ _

theorem Transfer.response (h : Transfer g q P Z D) {a b : ↥Λ} (ha : a ∈ D) (hb : b ∈ D) :
    Bridge.response G R a b ≤ Bridge.response g q (P a.val) (P b.val) := by
  rw [← residual_single, ← residual_single]
  exact h.residual (h.single ha) (h.single hb)

theorem Transfer.mag (h : Transfer g q P Z D) :
    Chain.mag G R D ≤ Chain.mag g q (D.image f) := by
  simpa only [Chain.Projection.power_one, Chain.variance_flat] using h.family 1

theorem Transfer.probe (h : Transfer g q P Z D) (hq : 0 ≤ q) :
    Chain.probe G R D D ≤ Chain.probe g q (D.image f) (D.image f) := by
  simp only [Chain.probe, Trial.markMass, Finset.sum_image h.injective]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun x hx => div_le_div_of_nonneg_right ?_ zero_le_two
  rw [← residual_pair _ (restrict_nonneg _ _), ← residual_pair _ hq]
  exact h.residual ((h.single hb).add (h.single ha)) ((h.single hx).add (h.single hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin
end
