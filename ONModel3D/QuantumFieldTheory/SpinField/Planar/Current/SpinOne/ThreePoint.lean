module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Definition

/-!
# The three-point function of one current and two spins

Conformal covariance leaves one amplitude for each ordered pair of
components, and permutation makes it antisymmetric. Point splitting
reads it from the spin-one square, which gives the coefficient −1/(4π).
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix Multiple
open scoped Topology

variable {G : Mixed} {K : Kernel 2} {Δ B : ℝ} {i j : Fin 2} {u v x y : Point 2}

theorem apart_injective (h : Apart u x y) : Function.Injective ![u, x, y] :=
  injective_three h.left h.right h.outer

/-- The mixed three-point function with a general polarization. -/
def triple (G : Mixed) (i j : Fin 2) : Triple := fun u x y v =>
  G 3 ![.inr ((), v), spin i, spin j] ![u, x, y]

private theorem update_vector (a : Label) (v : Point 2) (b c : Label) :
    Function.update ![a, b, c] 0 (.inr ((), v)) = ![.inr ((), v), b, c] := by
  funext k
  fin_cases k <;> rfl

theorem triple_covariant (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (i j : Fin 2) :
    Covariant Δ (triple G i j) where
  linear {u x y} h := by
    have hl := (hc.conserved 3 ![.inr ((), 0), spin i, spin j] _ (apart_injective h) 0 ()).1
    simp only [update_vector, Function.update_eq_self] at hl
    exact hl
  similarity {u x y} h v b Q r hQ hr := by
    have hs := hc.correlations.primary.similarity 3 ![.inr ((), v), spin i, spin j] _
      (apart_injective h) Q b r hQ hr
    have hl : ScalarCurrentKernel.transform Q ∘ ![.inr ((), v), spin i, spin j] =
        ![.inr ((), Q.mulVec v), spin i, spin j] := by
      funext k
      fin_cases k <;> rfl
    have hx : (fun k => r • Q.mulVec (![u, x, y] k) + b) =
        ![r • Q.mulVec u + b, r • Q.mulVec x + b, r • Q.mulVec y + b] := by
      funext k
      fin_cases k <;> rfl
    have hw : (∑ k, ScalarCurrentKernel.dimension (d := 2) (I := SpinVector) (A := Unit)
        (fun _ => Δ) (![.inr ((), v), spin i, spin j] k)) = 2 + 2 * Δ := by
      simp [Fin.sum_univ_three, ScalarCurrentKernel.dimension, spin]
      ring
    rw [hl, hx, hw] at hs
    exact hs
  inversion {u x y} h hu hx hy v := by
    have hz : ∀ k, ![u, x, y] k ≠ 0 := by
      intro k
      fin_cases k <;> assumption
    have hs := hc.correlations.primary.inversion 3 ![.inr ((), v), spin i, spin j] _
      (apart_injective h) hz
    have hl : (fun k => ScalarCurrentKernel.transform (reflection (![u, x, y] k))
        (![.inr ((), v), spin i, spin j] k)) =
        ![.inr ((), (reflection u).mulVec v), spin i, spin j] := by
      funext k
      fin_cases k <;> rfl
    have hx' : inversion ∘ ![u, x, y] = ![inversion u, inversion x, inversion y] := by
      funext k
      fin_cases k <;> rfl
    have hw : (∏ k, radius (![u, x, y] k) ^ (2 * ScalarCurrentKernel.dimension (d := 2)
        (I := SpinVector) (A := Unit) (fun _ => Δ) (![.inr ((), v), spin i, spin j] k))) =
        radius u ^ 4 * (radius x ^ (2 * Δ) * radius y ^ (2 * Δ)) := by
      simp only [Fin.prod_univ_three, ScalarCurrentKernel.dimension, spin, cons_val_zero,
        cons_val_one, cons_val_two, tail_cons, head_cons]
      rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
    rw [hl, hx', hw] at hs
    exact hs

/-- The amplitude of an ordered pair of real components. -/
def pairAmplitude (G : Mixed) (Δ : ℝ) (i j : Fin 2) : ℝ := amplitude Δ (triple G i j)

theorem triple_shape (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (h : Apart u x y) (v : Point 2) :
    triple G i j u x y v = pairAmplitude G Δ i j * shape Δ u x y v :=
  (triple_covariant hc i j).classify h v

theorem triple_swap (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (h : Apart u x y) (v : Point 2) : triple G j i u y x v = triple G i j u x y v := by
  have hp := hc.correlations.permutation 3 ![.inr ((), v), spin i, spin j] _
    (apart_injective h) (Equiv.swap 1 2)
  have he {α : Type} (a b c : α) : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
    funext k
    fin_cases k <;> rfl
  rw [he, he] at hp
  exact hp

/-- Exchange of the two spins reverses the invariant shape. -/
theorem pairAmplitude_swap (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (i j : Fin 2) :
    pairAmplitude G Δ j i = -pairAmplitude G Δ i j := by
  have he : (axis 0 : Point 2) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [axis] at this
  have ha := antipodal_apart he
  have hb : Apart (0 : Point 2) (-axis 0) (axis 0) := ⟨ha.right, ha.left, ha.outer.symm⟩
  have h := triple_swap (i := i) (j := j) hc ha (axis 0)
  rw [triple_shape hc ha, triple_shape hc hb, shape_swap, shape_reference] at h
  have hp : (2 : ℝ) / 2 ^ (2 * Δ - 1) ≠ 0 := by positivity
  apply mul_right_cancel₀ hp
  linarith only [h]

theorem pairAmplitude_eq (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (i j : Fin 2) :
    pairAmplitude G Δ i j = orientation i j * pairAmplitude G Δ 0 1 := by
  have h₀ := pairAmplitude_swap hc 0 0
  have h₁ := pairAmplitude_swap hc 1 1
  have h₂ := pairAmplitude_swap hc 0 1
  fin_cases i <;> fin_cases j <;> simp [orientation] <;> linarith only [h₀, h₁, h₂]

/-- One number fixes the three-point function for all color pairs. -/
theorem threePoint_of_amplitude (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (h : pairAmplitude G Δ 0 1 = -1 / (4 * Real.pi)) : HasCurrentThreePoint G Δ := by
  intro i j u x y hux huy hxy k
  have he := triple_shape (i := i) (j := j) hc ⟨hux, huy, hxy⟩ (axis k)
  have hd : shape Δ u x y (axis k) = (inversion (x - u) k - inversion (y - u) k) /
      (radius (x - y) ^ (2 * Δ - 1) * radius (x - u) * radius (y - u)) := by
    rw [shape, dotProduct_comm]
    simp [axis]
  rw [pairAmplitude_eq hc, h, hd] at he
  refine he.trans ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
