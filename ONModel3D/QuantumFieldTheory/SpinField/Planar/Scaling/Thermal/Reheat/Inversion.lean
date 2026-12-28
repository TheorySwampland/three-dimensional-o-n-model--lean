module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! For balanced signs the scale error can be paid by a power of
the same-temperature axial value. Each configuration needs only an
unbounded set of favorable mesh indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Critical.Drop (axial)
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open UniqueCFT.Kelvin (positions)
open Heat.Sign (charge coefficient read_eq)
open Reheat.Reconstruction (Balanced signed difference Comparison)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing}
    {b : ℕ → Band} {Δ : ℝ} {V : Set (Point 2)} {n : ℕ} {x : Config 2 n}

def cellCharge (β : ℝ) (a : Spacing) (s : Fin n → Bool) (x : Config 2 n) : ℝ :=
  readCharge (XY.freeState β) (Heat.Sign.charge s (Collision.cell a ∘ x))

/-- The realizing meshes may also depend on the tolerance and labels.
The estimate itself contains no field multiplier. -/
def Inversion (S : LatticeFamily) (P : FieldLaw 2) (Δ : ℝ) (V : Set (Point 2)) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ s : Fin n → Bool, Balanced s → ∀ x : Config 2 n,
    Function.Injective x → (∀ i, x i ∈ V) → ∀ ε > (0 : ℝ),
    ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z P ∧ ∃ᶠ j in atTop,
      cellCharge (b j) (a j) s x - FirstZero.Ball.weight (-Δ) x * cellCharge (b j) (a j) s (positions x) ≤
        ε * axial (XY.freeState (b j)) (meshRadius (a j)) ^ (n/2)

theorem Realization.signed_limit (h : Realization S b a z P) (hS : IsRawField S)
    (s : Fin n → Bool) (hi : Function.Injective x) :
    Tendsto (signed b a z s x) atTop
      (𝓝 (∑ l : Fin n → Fin 2, coefficient s l * Equator.Magnetic.kernel P n l x)) := by
  have hv := Equator.Magnetic.rounded_limit h.fine (tendsto_const_nhds (x := x))
  refine (tendsto_finsetSum _ fun l _ =>
    (h.moving hS l hi hv).const_mul (coefficient s l)).congr fun j => ?_
  rw [signed, read_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Inversion.comparison (hi : Inversion S P Δ V)
    (h : Realization S b a z P) (hS : IsRawField S) :
    Comparison b a z Δ V := by
  intro n hn s hs x hx hv
  have ht := (h.signed_limit hS s hx).sub
    ((h.signed_limit hS s (Reconstruction.inverted hx)).const_mul (FirstZero.Ball.weight (-Δ) x))
  let D := (∑ l : Fin n → Fin 2, coefficient s l * Equator.Magnetic.kernel P n l x) -
    FirstZero.Ball.weight (-Δ) x * ∑ l : Fin n → Fin 2, coefficient s l * Equator.Magnetic.kernel P n l (positions x)
  have hd : Tendsto (difference b a z Δ s x) atTop (𝓝 D) := ht
  have he : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hs.even)

  have hD : D ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨b', a', z', hr, hf⟩ := hi n hn s hs x hx hv ε hε
    have hd' : Tendsto (difference b' a' z' Δ s x) atTop (𝓝 D) :=
      (hr.signed_limit hS s hx).sub
        ((hr.signed_limit hS s (Reconstruction.inverted hx)).const_mul (FirstZero.Ball.weight (-Δ) x))
    have hu := (hr.unit.pow (n/2)).const_mul ε
    rw [one_pow, mul_one] at hu
    refine le_of_tendsto_of_tendsto_of_frequently hd' hu ?_
    apply hf.mono
    intro j hj
    simp only [difference, signed, mul_pow, ← pow_mul, he]
    simpa only [cellCharge, mul_sub, mul_left_comm] using
      (mul_le_mul_of_nonneg_left hj (pow_nonneg (z' j).property.le n))
  have hmax := hd.max (tendsto_const_nhds (x := (0 : ℝ)))
  rwa [max_eq_right hD] at hmax

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
