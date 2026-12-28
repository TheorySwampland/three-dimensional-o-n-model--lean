module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Place

/-! # Averaging the two distinguished signs independently -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {a b : V}

def override (a b : V) (w : V → Bool) (l r : Bool) (i : V) : Bool :=
  if i = a then l else if i = b then r else w i

def swap (a b : V) (z : Bool × Bool × (V → Bool)) : Bool × Bool × (V → Bool) :=
  (z.2.2 a, z.2.2 b, override a b z.2.2 z.1 z.2.1)

omit [Fintype V] in
theorem swap_swap (hab : a ≠ b) (z : Bool × Bool × (V → Bool)) :
    swap a b (swap a b z) = z := by
  rcases z with ⟨l, r, w⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [swap, override]
  · simp [swap, override, hab.symm]
  · funext i
    by_cases ha : i = a
    · simp [swap, override, ha]
    by_cases hb : i = b <;> simp [swap, override, ha, hb, hab.symm]

theorem sign_average (hab : a ≠ b) (F : Bool → Bool → (V → Bool) → ℝ)
    (he : ∀ l r w w', (∀ i, i ≠ a → i ≠ b → w i = w' i) → F l r w = F l r w') :
    4 * (∑ w, F (w a) (w b) w) = ∑ l, ∑ r, ∑ w, F l r w := by
  let e : Equiv.Perm (Bool × Bool × (V → Bool)) :=
    ⟨swap a b, swap a b, swap_swap hab, swap_swap hab⟩
  let f (v : Bool × Bool × (V → Bool)) := F v.1 v.2.1 v.2.2
  have h (l r : Bool) (w : V → Bool) : f (e (l, r, w)) = F (w a) (w b) w := by
    apply he
    intro i hi hj
    exact (ite_eq_right hi).trans (ite_eq_right hj)
  have hf := Equiv.sum_comp e f
  simp only [Fintype.sum_prod_type, h, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat] at hf
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
  exact hf

omit [Fintype V] in
theorem place_fixed (S T : Finset V) (ha : a ∈ S) (hb : b ∈ T)
    (l r : Bool) (u : V → I) (w w' z : V → Bool)
    (he : ∀ i, i ≠ a → i ≠ b → w i = w' i) :
    place S T l r (signedPair u w z) = place S T l r (signedPair u w' z) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i ∈ S
  · simp [place, hi]
  by_cases hj : i ∈ T
  · simp [place, hj]
  have hw := he i (fun h => hi (h.symm ▸ ha)) (fun h => hj (h.symm ▸ hb))
  simp [place, hi, hj, signedPair, signedCoordinate, hw]

/-- Sum over both independent families of signs, leaving the two
selected signs with a uniform prior. -/
theorem two_signs {S T : Finset V} (hd : Disjoint S T) (ha : a ∈ S) (hb : b ∈ T)
    {x y X Y : E → V} (hx : ∀ e, x e ∉ S ∪ T → X e = x e)
    (hy : ∀ e, y e ∉ S ∪ T → Y e = y e)
    (K : E → ℝ) (f : Bool → Bool → ℝ) (u : V → I) :
    4 * (∑ w, ∑ z, f (w a) (w b) * (signWeight (collapse S T a b ∘ x) (collapse S T a b ∘ y)
      K (raised (S ∪ T) u) w * signWeight X Y (eraseEnds (S ∪ T) x y K)
      (raised (S ∪ T) (otherBlock u)) z)) =
      ∑ l, ∑ r, ∑ w, ∑ z, f l r * planarWeight x y K (place S T l r (signedPair u w z)) := by
  have hab : a ≠ b := fun he => Finset.disjoint_left.mp hd ha (he.symm ▸ hb)
  have h := sign_average hab
    (fun l r w => ∑ z, f l r * planarWeight x y K (place S T l r (signedPair u w z))) (by
      intro l r w w' he
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [place_fixed S T ha hb l r u w w' z he])
  simpa only [placed_weight ha hb hx hy] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
