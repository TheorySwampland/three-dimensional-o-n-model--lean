module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Direction

/-!
# The current two-point function and its sign

Splitting the first of two currents leaves a three-point function in
which the pair collapses. The secant of the inversion gives the
reflection matrix and the coefficient (16π²B)⁻¹. It is positive because
the spin-one square is a norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix Multiple
open scoped Topology

variable {G : Mixed} {K : Kernel 2} {Δ B h : ℝ} {i j : Fin 2} {u v w x y z : Point 2}

theorem triple_last (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (h : Apart u x y)
    (v : Point 2) : G 3 ![spin i, spin j, .inr ((), v)] ![x, y, u] = triple G i j u x y v := by
  have hp := hc.correlations.permutation 3 ![.inr ((), v), spin i, spin j] _
    (apart_injective h) (finRotate 3)
  have he {α : Type} (a b c : α) : ![a, b, c] ∘ finRotate 3 = ![b, c, a] := by
    funext k
    fin_cases k <;> rfl
  rw [he, he] at hp
  exact hp

/-- The divided difference of the inverted separations around z. -/
def collapse (z v : Point 2) (h : ℝ) : Point 2 :=
  (radius (h • v + z) ^ 3 * radius (-(h • v) + z) ^ 3)⁻¹ • secant (-z) v h

theorem collapse_tendsto (hz : z ≠ 0) (v : Point 2) :
    Tendsto (collapse z v) (𝓝[>] 0)
      (𝓝 ((radius z ^ 4)⁻¹ • (v - (2 * (z ⬝ᵥ v) / radius z ^ 2) • z))) := by
  have hr := (radius_pos hz).ne'
  have h₁ : Continuous fun h : ℝ => radius (h • v + z) ^ 3 * radius (-(h • v) + z) ^ 3 :=
    ((continuous_radius.comp (by fun_prop)).pow 3).mul
      ((continuous_radius.comp (by fun_prop)).pow 3)
  have h₂ : Continuous (secant (-z) v) := by unfold secant; fun_prop
  have hc : ContinuousAt (collapse z v) 0 :=
    (h₁.continuousAt.inv₀ (by simp [hr])).smul h₂.continuousAt
  have he : collapse z v 0 =
      (radius z ^ 4)⁻¹ • (v - (2 * (z ⬝ᵥ v) / radius z ^ 2) • z) := by
    funext k
    simp only [collapse, secant, zero_smul, neg_zero, zero_add, radius_neg, neg_dotProduct,
      Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    field_simp
    ring
  rw [← he]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- At finite width the split first current is a divided difference. -/
theorem splitPair_vector (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (ha : pairAmplitude G Δ 0 1 = -1 / (4 * Real.pi)) (B : ℝ) (hh : 0 < h)
    (hv : radius v = 1) (hp : h • v ≠ y - x) (hn : -(h • v) ≠ y - x) (w : Point 2) :
    splitPair G Δ B h v x ![.inr ((), w)] ![y] =
      (16 * Real.pi ^ 2 * B)⁻¹ * (w ⬝ᵥ collapse (x - y) v h) := by
  have hv' : v ≠ 0 := by
    intro he
    simp [he, radius] at hv
  have hne : h • v ≠ -(h • v) := fun he => smul_ne_zero hh.ne' hv' (self_eq_neg.mp he)
  have hd : Apart y (x - h • v) (x + h • v) := by
    refine ⟨fun he => hn ?_, fun he => hp ?_, fun he => hne ?_⟩
    · rw [he]; abel
    · rw [he]; abel
    · rw [sub_eq_add_neg] at he
      exact (add_left_cancel he).symm
  have e₁ : x - h • v - y = -(h • v) - (y - x) := by abel
  have e₂ : x + h • v - y = h • v - (y - x) := by abel
  have e₃ : x - h • v - (x + h • v) = -((2 * h) • v) := by module
  have hs := inversion_secant hv hp hn
  have hR₁ := (radius_pos (sub_ne_zero.mpr hp)).ne'
  have hR₂ := (radius_pos (sub_ne_zero.mpr hn)).ne'
  have hq := (Real.rpow_pos_of_pos (show 0 < 2 * h by positivity) (2 * Δ - 2)).ne'
  have hw : (2 * h) ^ (2 * Δ - 1) = (2 * h) ^ (2 * Δ - 2) * (2 * h) := by
    rw [show 2 * Δ - 1 = 2 * Δ - 2 + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
  have ht (a b : Fin 2) : G 3 (Fin.cons (spin a) (Fin.cons (spin b) ![.inr ((), w)]))
      (Fin.cons (x - h • v) (Fin.cons (x + h • v) ![y])) =
      triple G a b y (x - h • v) (x + h • v) w := triple_last hc hd w
  have hsh : shape Δ y (x - h • v) (x + h • v) w =
      -((2 * h) ^ (2 * Δ - 2))⁻¹ * (w ⬝ᵥ collapse (x - y) v h) := by
    rw [shape, e₁, e₂, e₃, radius_neg, radius_smul (by positivity), hv, mul_one, hw,
      ← neg_sub (inversion (h • v - (y - x))), hs, dotProduct_neg, dotProduct_smul, collapse,
      dotProduct_smul, neg_sub, show h • v + (x - y) = h • v - (y - x) by abel,
      show -(h • v) + (x - y) = -(h • v) - (y - x) by abel, smul_eq_mul, smul_eq_mul]
    field_simp
  simp only [splitPair, ht, triple_shape hc hd, pairAmplitude_swap hc 0 1, ha, hsh]
  field_simp
  ring

/-- The two-current coefficient is the inverse of the splitting parameter. -/
theorem twoPoint_of_amplitude (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hs : HasSingleSplitting G Δ B) (ha : pairAmplitude G Δ 0 1 = -1 / (4 * Real.pi)) :
    HasCurrentTwoPoint G (Lattice.currentCoefficient B) := by
  intro i j x y hxy
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hv : radius (axis i : Point 2) = 1 := by simp [axis, radius, Pi.single_apply]
  have hw : Continuous fun q : Point 2 => (axis j : Point 2) ⬝ᵥ q := by
    unfold dotProduct
    fun_prop
  have hl := ((hw.tendsto _).comp (collapse_tendsto hz (axis i))).const_mul
    (16 * Real.pi ^ 2 * B)⁻¹
  have ht := hs 1 ![vector j] ![y] x (injective_two hxy) (axis i) hv
  have he := tendsto_nhds_unique (ht.congr' ?_) hl
  · refine he.trans ?_
    have h₁ : (axis j : Point 2) ⬝ᵥ axis i = if i = j then 1 else 0 := by
      simp [axis, Pi.single_apply]
    have h₂ : (axis j : Point 2) ⬝ᵥ (x - y) = (x - y) j := by simp [axis]
    have h₃ : (x - y) ⬝ᵥ (axis i : Point 2) = (x - y) i := by simp [axis]
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, h₁, h₂, h₃, Lattice.currentCoefficient,
      smul_eq_mul, smul_eq_mul]
    ring
  · filter_upwards [near_antipodal (sub_ne_zero.mpr hxy.symm) (axis i)] with h hh
    exact splitPair_vector hc ha B hh.1 hv hh.2.1 hh.2.2 (axis j)

/-- The splitting parameter equals the spin-one value. It is a squared
norm, so a nonzero parameter is positive. -/
theorem positive_of_nonzero {G' : ScalarStressKernel 2 (Fin 2)}
    (hc : G'.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G' 4 (.inl ∘ l) x = K 4 l x)
    (hB : B ≠ 0) (h₁ : HasSpinOne (K 4) Δ B) : 0 < B := by
  refine lt_of_le_of_ne (ge_of_tendsto (h₁ _ (Stress.Shear.Angle.radius_e 0)) ?_) hB.symm
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one)] with r hr hr'
  exact square_nonneg hc hm (Stress.Shear.Angle.radius_e 0) r hr hr'

theorem currentCoefficient_pos (hB : 0 < B) : 0 < Lattice.currentCoefficient B := by
  unfold Lattice.currentCoefficient
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
