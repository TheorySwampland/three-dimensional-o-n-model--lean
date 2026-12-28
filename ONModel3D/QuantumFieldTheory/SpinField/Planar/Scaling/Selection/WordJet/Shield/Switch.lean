module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Variation
import Mathlib.Tactic.Ring

/-! Exchange of the inside portions of two samples with a common base
record. Conditional product weights give exact exchange invariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset

variable {Ω B R : Type} {s : Finset Ω} {q r : Ω → ℝ} {b : Ω → B} {δ : ℝ}
    {σ : Ω → Ω → Ω}

/-- The carrier includes null atoms. The exchange may be the identity
on pairs with incompatible base records. -/
structure Switch (s : Finset Ω) (b : Ω → B) (σ : Ω → Ω → Ω) : Prop where
  mem : ∀ x ∈ s, ∀ y ∈ s, σ x y ∈ s
  base : ∀ x ∈ s, ∀ y ∈ s, b (σ x y) = b x
  twice : ∀ x ∈ s, ∀ y ∈ s, σ (σ x y) (σ y x) = x

def Preserved [Mul R] (s : Finset Ω) (b : Ω → B) (σ : Ω → Ω → Ω) (f : Ω → R) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, b x = b y → f (σ x y) * f (σ y x) = f x * f y

theorem preserved_of_split [CommMonoid R] {f g h : Ω → R}
    (hσ : Switch s b σ)
    (he : ∀ x ∈ s, f x = g x * h x)
    (hg : ∀ x ∈ s, ∀ y ∈ s, b x = b y → g (σ x y) = g x)
    (hh : ∀ x ∈ s, ∀ y ∈ s, b x = b y → h (σ x y) = h y) :
    Preserved s b σ f := by
  intro x hx y hy hb
  rw [he _ (hσ.mem x hx y hy), he _ (hσ.mem y hy x hx),
    hg x hx y hy hb, hh x hx y hy hb, hg y hy x hx hb.symm, hh y hy x hx hb.symm,
    he x hx, he y hy]
  ac_rfl

theorem Preserved.mul [CommMonoid R] {f g : Ω → R}
    (hf : Preserved s b σ f) (hg : Preserved s b σ g) :
    Preserved s b σ (fun x => f x * g x) := by
  intro x hx y hy hb
  rw [mul_mul_mul_comm, hf x hx y hy hb, hg x hx y hy hb, mul_mul_mul_comm]

theorem Preserved.prod [CommMonoid R] {I : Type} {S : Finset I} {F : I → Ω → R}
    (h : ∀ i ∈ S, Preserved s b σ (F i)) :
    Preserved s b σ (fun x => ∏ i ∈ S, F i x) := by
  intro x hx y hy hb
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => h i hi x hx y hy hb

theorem Switch.twin (h : Switch s b σ) (hp : Preserved s b σ r)
    {x y : Ω} (hx : x ∈ s) (hy : y ∈ s) :
    twin s r b (σ x y) (σ y x) = twin s r b x y := by
  have he : (b (σ y x) = b (σ x y)) ↔ b y = b x := by rw [h.base x hx y hy, h.base y hy x hx]
  by_cases hb : b y = b x
  · have hm : mass s r b (σ x y) = mass s r b x := by
      unfold mass
      rw [h.base x hx y hy]
    simp only [Shield.twin, kernel, ite_eq_left hb, ite_eq_left (he.mpr hb), hm]
    rw [mul_left_comm, hp x hx y hy hb.symm, mul_left_comm]
  simp only [Shield.twin, kernel, ite_eq_right hb, ite_eq_right (mt he.mp hb), mul_zero]

theorem Switch.total (h : Switch s b σ) (hp : Preserved s b σ r)
    (G : Ω → Ω → ℝ) :
    total s r b G = total s r b (fun x y => G (σ x y) (σ y x)) := by
  let τ (z : Ω × Ω) := (σ z.1 z.2, σ z.2 z.1)
  have hτ (z : Ω × Ω) (hz : z ∈ s ×ˢ s) : τ z ∈ s ×ˢ s := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨h.mem _ hx _ hy, h.mem _ hy _ hx⟩
  have h₂ (z : Ω × Ω) (hz : z ∈ s ×ˢ s) : τ (τ z) = z := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact Prod.ext (h.twice _ hx _ hy) (h.twice _ hy _ hx)
  unfold Shield.total
  rw [← sum_product', ← sum_product']
  refine sum_nbij' τ τ hτ hτ h₂ h₂ fun z hz => ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  simp only [τ, h.twin hp hx hy, h.twice _ hx _ hy, h.twice _ hy _ hx]

theorem Switch.mix (h : Switch s b σ) (hp : Preserved s b σ r)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hr : ∀ x ∈ s, 0 ≤ r x)
    (hm : ∀ x ∈ s, mass s q b x = mass s r b x) (hd : ∑ x ∈ s, |q x-r x| ≤ δ) :
    mix s q b σ (4*δ) :=
  mix_of_product hq hr hm hd (h.total hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
