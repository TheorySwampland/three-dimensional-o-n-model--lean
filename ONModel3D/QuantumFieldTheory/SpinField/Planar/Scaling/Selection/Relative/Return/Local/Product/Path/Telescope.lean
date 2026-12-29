module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Input

/-! The complete finite path uses one input price per site. Its
terminal term uses the representatives at the last stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Finset
open Reference.Action
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Digit.Hole (ShiftedTail)
open Band (Spectrum)
open Band.Path (Ready walk amount amount_mono amount_nonneg pathRate pathRate_nonneg
  pathRate_product_telescope)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
  {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)

theorem path_total (V : Spectrum s T) (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)
    (hs : ShiftedTail v) {γ : Fin q → ℝ} (hγ : ∀ i, γ i ≤ T)
    {W : ℝ} (hW : (∑ i, γ i) ≤ W) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C) :
    ∃ N l j : ℕ, 2 ≤ j ∧ ∃ H ≥ (0:ℝ), ∀ (f : ℕ → ℝ) (n : ℕ)
      (u : Fin q → Site) (x : Fin q → Test),
      (∀ i, Ready m (2*q+2) (u i) n) →
      (∀ i, V.Above a M (γ i) (x i)) →
      (∀ t < n, |f (t+1)-f t| ≤
        C*(∏ i, amount v M k p (pathInput a M (u i) t (x i)))*
          ((width m:ℝ)^(-W))^(n-(t+1))) →
      |f n| ≤ C*(∏ i, amount v M k p (representative a M (walk s (u i) n (x i)))) →
      |f 0| ≤ H*pathRate m (∑ i, γ i) N n*(∏ i, amount v M l j (x i)) := by
  have hm : 1 ≤ m := by
    have hw : 2 < width m := by exact_mod_cast v.wide
    unfold width at hw
    omega
  choose N l j hj D hD hpath using fun i => pathInput_bound V a M hs (hγ i) (2*q+2) k hp
  let l₀ := univ.sup l
  let j₀ := max 2 (univ.sup j)
  let θ := (width m:ℝ)^(-W)
  let C₀ := C*max 1 θ⁻¹
  have hθ : 0 < θ := Spectrum.rate_positive v W
  have hC₀ : 0 ≤ C₀ := mul_nonneg hC (zero_le_one.trans (le_max_left _ _))
  let H := C₀*(∏ i, D i)
  have hH : 0 ≤ H := mul_nonneg hC₀ (prod_nonneg fun i _ => hD i)
  refine ⟨(∑ i, N i)+1,l₀,j₀,le_max_left _ _,H,hH,?_⟩
  intro f n u x hr hx he hz
  let X (t : ℕ) (i : Fin q) :=
    if t < n then amount v M k p (pathInput a M (u i) t (x i))
    else amount v M k p (representative a M (walk s (u i) t (x i)))
  let B (i : Fin q) := D i * amount v M l₀ j₀ (x i)
  have hX₀ (t : ℕ) (i : Fin q) : 0 ≤ X t i := by
    dsimp only [X]
    split <;> exact amount_nonneg k p _
  have hB₀ (i : Fin q) : 0 ≤ B i :=
    mul_nonneg (hD i) (amount_nonneg l₀ j₀ (x i))
  have hX (t : ℕ) (ht : t ≤ n) (i : Fin q) :
      X t i ≤ pathRate m (γ i) (N i) t * B i := by
    have hready : Ready m (2*q+2) (u i) t := fun a b hab hb => hr i a b (hab.trans ht) hb
    have hl : l i ≤ l₀ := le_sup (f := l) (mem_univ i)
    have hj' : j i ≤ j₀ := (le_sup (f := j) (mem_univ i)).trans (le_max_right _ _)
    calc
      _ ≤ amount v M k p (pathInput a M (u i) t (x i)) +
          amount v M k p (representative a M (walk s (u i) t (x i))) := by
        dsimp only [X]
        split
        · exact le_add_of_nonneg_right (amount_nonneg k p _)
        · exact le_add_of_nonneg_left (amount_nonneg k p _)
      _ ≤ pathRate m (γ i) (N i) t * (D i * amount v M (l i) (j i) (x i)) :=
        hpath i (u i) t (x i) hready (hx i)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (amount_mono (hj i) hj' hl (x i)) (hD i)) (pathRate_nonneg ..)
  have hstep (t : ℕ) (ht : t < n) :
      |f (t+1)-f t| ≤ (C₀*(∏ i, X t i))*θ^(n-t) := by
    have hprod : (∏ i, X t i) = ∏ i, amount v M k p (pathInput a M (u i) t (x i)) := by
      simp only [X,ite_eq_left ht]
    have hpow : θ^(n-(t+1)) = θ⁻¹*θ^(n-t) := by
      rw [show n-t = (n-(t+1))+1 by omega,pow_succ',← mul_assoc,
        inv_mul_cancel₀ hθ.ne',one_mul]
    have h := he t ht
    change |f (t+1)-f t| ≤ C*(∏ i, amount v M k p (pathInput a M (u i) t (x i)))*θ^(n-(t+1)) at h
    rw [← hprod,hpow] at h
    refine h.trans ?_
    calc
      _ = ((C*θ⁻¹)*(∏ i, X t i))*θ^(n-t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hC)
          (prod_nonneg fun i _ => hX₀ t i)) (pow_nonneg hθ.le _)
  have hlast : |f n| ≤ C₀*(∏ i, X n i) := by
    have hprod : (∏ i, X n i) = ∏ i, amount v M k p
        (representative a M (walk s (u i) n (x i))) := by
      simp only [X,lt_irrefl,ite_false]
    rw [← hprod] at hz
    refine hz.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hX₀ n i))
    exact le_mul_of_one_le_right hC (le_max_left _ _)
  refine (pathRate_product_telescope hm γ N hW hC₀ hB₀ f n (fun t _ => hX₀ t)
    hX hstep hlast).trans_eq ?_
  dsimp only [B,H]
  rw [prod_mul_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
