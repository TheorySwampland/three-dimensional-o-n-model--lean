module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! A one-sided comparison of balanced magnetic words on an
inversion-invariant patch controls both directions. The multiplier,
inverse temperature and rounded positions refer to the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open FirstZero.Ball (Away)
open Length (Band)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {n : ℕ} {b : ℕ → Band} {a z : ℕ → Spacing} {Δ : ℝ} {V : Set (Point 2)}
  {s : Fin n → Bool} {X : Config 2 n}

theorem Balanced.even (h : Balanced s) : Even n := by
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => s i = true)
  unfold Balanced at h
  rw [← h, Finset.card_univ, Fintype.card_fin] at he
  exact ⟨_,he.symm⟩

def signed (b : ℕ → Band) (a z : ℕ → Spacing) (s : Fin n → Bool) (X : Config 2 n) (j : ℕ) : ℝ :=
  (z j).val ^ n * readCharge (XY.freeState (b j)) (Heat.Sign.charge s (Collision.cell (a j) ∘ X))

def difference (b : ℕ → Band) (a z : ℕ → Spacing) (Δ : ℝ) (s : Fin n → Bool)
    (X : Config 2 n) (j : ℕ) : ℝ :=
  signed b a z s X j - FirstZero.Ball.weight (-Δ) X * signed b a z s (positions X) j

/-- The two-point word is already fixed by the measured unit and
similarities. The local test starts at order four. -/
def Comparison (b : ℕ → Band) (a z : ℕ → Spacing) (Δ : ℝ) (V : Set (Point 2)) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ s : Fin n → Bool, Balanced s → ∀ X : Config 2 n,
    Function.Injective X → (∀ i, X i ∈ V) →
    Tendsto (fun j => max (difference b a z Δ s X j) 0) atTop (𝓝 0)

theorem inverted (hi : Function.Injective X) : Function.Injective (positions X) :=
  UniqueCFT.Kelvin.inv_bijective.injective.comp hi

private theorem cancel (Δ : ℝ) (hx : Away X) :
    FirstZero.Ball.weight (-Δ) X * FirstZero.Ball.weight (-Δ) (positions X) = 1 := by
  rw [FirstZero.Ball.weight,FirstZero.Ball.weight,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have hr : Interaction.radius (positions X i) = (Interaction.radius (X i))⁻¹ :=
    UniqueCFT.Kelvin.radius_inv (hx i)
  rw [hr, Real.inv_rpow (radius_pos (hx i)).le]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos (radius_pos (hx i)) _).ne'

theorem Comparison.both (h : Comparison b a z Δ V)
    (hz : 0 ∉ V) (hv : Set.MapsTo UniqueCFT.Kelvin.inv V V)
    (hn : n ≠ 0) (hp : n ≠ 2) (hi : Function.Injective X) (hx : ∀ i, X i ∈ V)
    (s : Fin n → Bool) : Tendsto (difference b a z Δ s X) atTop (𝓝 0) := by
  by_cases hs : Balanced s
  · obtain ⟨m,hm⟩ := hs.even
    have hn' : 4 ≤ n := by omega
    have ht := h n hn' s hs X hi hx
    have hu := h n hn' s hs (positions X) (inverted hi) (fun i => hv (hx i))
    have ha : Away X := fun i he => hz (he ▸ hx i)
    let w := FirstZero.Ball.weight (-Δ) X
    have hw : 0 < w := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (ha i)) _
    have hl := (hu.const_mul w).neg
    rw [mul_zero,neg_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl ht ?_ (fun j => le_max_left _ _)
    intro j
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_left _ _) hw.le)) ?_
    simp only [difference,UniqueCFT.Kelvin.positions_twice,w,mul_sub,← mul_assoc,cancel Δ ha,
      one_mul,neg_sub, le_refl]
  · refine tendsto_const_nhds.congr fun j => ?_
    simp only [difference,signed,unbalanced (Length.Return.Active.band (b j)) hs,
      mul_zero, sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
end
