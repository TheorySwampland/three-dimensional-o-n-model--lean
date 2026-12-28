module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Comparison
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph

/-! # Fixing two end signs in planar coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

open LayerBridge.Twist

variable {V E : Type} [DecidableEq V] {S T : Finset V} {x y X Y : E → V}
    {a b : V}

def collapse (S T : Finset V) (a b : V) (i : V) : V :=
  if i ∈ S then a else if i ∈ T then b else i

theorem collapse_left (ha : a ∈ S) : collapse S T a b a = a := ite_eq_left ha

theorem collapse_right (hd : Disjoint S T) (hb : b ∈ T) : collapse S T a b b = b :=
  (ite_eq_right (Finset.disjoint_left.mp hd.symm hb)).trans (ite_eq_left hb)

theorem collapse_idem (hd : Disjoint S T) (ha : a ∈ S) (hb : b ∈ T) (i : V) :
    collapse S T a b (collapse S T a b i) = collapse S T a b i := by
  by_cases hi : i ∈ S
  · rw [show collapse S T a b i = a from ite_eq_left hi, collapse_left ha]
  by_cases hj : i ∈ T
  · rw [show collapse S T a b i = b from (ite_eq_right hi).trans (ite_eq_left hj),
      collapse_right hd hb]
  simp [collapse, hi, hj]

theorem collapse_raised (ha : a ∈ S) (hb : b ∈ T) (u : V → I) (i : V) :
    raised (S ∪ T) u (collapse S T a b i) = raised (S ∪ T) u i := by
  by_cases hi : i ∈ S
  · simp [collapse, hi, raised, ha]
  by_cases hj : i ∈ T <;> simp [collapse, hi, hj, raised, hb]

/-- The second color has no bonds meeting the endpoints. -/
def eraseEnds (D : Finset V) (x y : E → V) (K : E → ℝ) (e : E) : ℝ :=
  if x e ∈ D ∨ y e ∈ D then 0 else K e

def place (S T : Finset V) (l r : Bool) (P : (V → ℝ) × (V → ℝ)) :
    (V → ℝ) × (V → ℝ) :=
  (fun i => if i ∈ S then sign l else if i ∈ T then sign r else P.1 i,
   fun i => if i ∈ S ∪ T then 0 else P.2 i)

theorem continuous_place (S T : Finset V) (l r : Bool) : Continuous (place S T l r) := by
  unfold place
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · split
    · exact continuous_const
    · split
      · exact continuous_const
      · exact (continuous_apply _).comp continuous_fst
  · split
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_snd

theorem raised_sign {D : Finset V} {i : V} (hi : i ∈ D) (u : V → I) (ω : V → Bool) :
    signedCoordinate (raised D u) ω i = sign (ω i) := by
  simp [signedCoordinate, radius, raised, hi]

theorem first_place (ha : a ∈ S) (hb : b ∈ T) (u : V → I) (w z : V → Bool) (i : V) :
    (place S T (w a) (w b) (signedPair u w z)).1 i =
      signedCoordinate (raised (S ∪ T) u) w (collapse S T a b i) := by
  by_cases hs : i ∈ S
  · simp only [place, collapse, ite_eq_left hs, raised_sign (Finset.mem_union_left T ha)]
  by_cases ht : i ∈ T
  · simp only [place, collapse, ite_eq_right hs, ite_eq_left ht, raised_sign (Finset.mem_union_right S hb)]
  simp [signedPair, place, collapse, signedCoordinate, radius, raised, hs, ht]

theorem second_place (hx : ∀ e, x e ∉ S ∪ T → X e = x e)
    (hy : ∀ e, y e ∉ S ∪ T → Y e = y e) (K : E → ℝ)
    (u : V → I) (w z : V → Bool) (l r : Bool) (e : E) :
    K e * ((place S T l r (signedPair u w z)).2 (x e) *
      (place S T l r (signedPair u w z)).2 (y e)) =
    eraseEnds (S ∪ T) x y K e *
      (signedCoordinate (raised (S ∪ T) (otherBlock u)) z (X e) *
        signedCoordinate (raised (S ∪ T) (otherBlock u)) z (Y e)) := by
  by_cases h₁ : x e ∈ S ∪ T
  · simp only [eraseEnds, ite_eq_left (Or.inl h₁), place, ite_eq_left h₁, zero_mul, mul_zero]
  by_cases h₂ : y e ∈ S ∪ T
  · simp only [eraseEnds, ite_eq_left (Or.inr h₂), place, ite_eq_left h₂, zero_mul, mul_zero]
  simp only [eraseEnds, ite_eq_right (not_or.mpr ⟨h₁, h₂⟩), place, ite_eq_right h₁,
    ite_eq_right h₂, hx e h₁, hy e h₂, signedPair, signedCoordinate, radius, raised]

variable [Fintype E]

theorem placed_weight (ha : a ∈ S) (hb : b ∈ T)
    (hx : ∀ e, x e ∉ S ∪ T → X e = x e) (hy : ∀ e, y e ∉ S ∪ T → Y e = y e)
    (K : E → ℝ) (u : V → I) (w z : V → Bool) :
    planarWeight x y K (place S T (w a) (w b) (signedPair u w z)) =
      signWeight (collapse S T a b ∘ x) (collapse S T a b ∘ y) K (raised (S ∪ T) u) w *
        signWeight X Y (eraseEnds (S ∪ T) x y K) (raised (S ∪ T) (otherBlock u)) z := by
  simp only [planarWeight, mul_add, Finset.sum_add_distrib, Real.exp_add, signWeight,
    first_place ha hb, second_place hx hy, Function.comp_apply]

theorem continuous_placed (S T : Finset V) (x y : E → V) (K : E → ℝ) (l r : Bool) :
    Continuous (fun P => planarWeight x y K (place S T l r P)) := by
  have hc : Continuous (planarWeight x y K) := by unfold planarWeight; fun_prop
  exact hc.comp (continuous_place _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
