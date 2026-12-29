module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Distortion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Spread each fixed magnetic site over an independent small box.
On the resulting larger position space the usual forest estimate
applies, with the same order and the same cumulant cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

variable {n p M R K : ℕ} {a C d : ℝ} {y : Fin p → LatticeBond}
    {U : (Fin n → LatticeBond) → ℝ}

private theorem count (p R : ℕ) (hd : 0 < d) :
    ((d * R)^3)^p ≤
      (Fintype.card (Fin p → Fin 3 → Fin (⌊d * R⌋₊ + 1)) : ℝ) := by
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le _) _

/-- A single extension works for every nonnegative test of the
integrand. In particular it works both for absolute values and for
the excess above any cutoff. -/
theorem Pinned.lift (h : Pinned M R K a C y U) (hR : 0 < R) (ha : 0 ≤ a) (hC : 0 < C)
    (hd : 0 < d) (hd' : d ≤ 1) (hy : Spaced R d y) :
    ∃ V : (Fin n ⊕ Fin p → LatticeBond) → ℝ,
      Dominated (2*M+2) R K a (enlarged a C) V ∧
      ∀ φ : ℝ → ℝ, (∀ b, 0 ≤ φ b) →
        (d^3)^p * mass M R (φ ∘ U) ≤ mass (2*M+2) R (φ ∘ V) := by
  let B := ⌊d * R⌋₊
  have hb : B ≤ R := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hd')
  have hs (i j) (hne : i ≠ j) : (B:ℝ) ≤ ‖(y i).1 - (y j).1‖ :=
    (Nat.floor_le (by positivity : 0 ≤ d * R)).trans (hy.2 i j hne)
  obtain ⟨F,hf,hF⟩ := Spread.maps (y := y) M hb hs
  let D := Fin p → Fin 3 → Fin (B+1)
  let f : Arrangement D M R n → Fin n ⊕ Fin p → LatticeBond := place F y
  have hi : Function.Injective f := place_injective hf (fun j => (hF j).1)
  let V := Function.extend f (fun w => U w.2.val) (fun _ => (0:ℝ))
  have he (w) : V (f w) = U w.2.val := hi.extend_apply _ _ _
  refine ⟨V,?_,fun φ hφ => ?_⟩
  · intro z _
    by_cases hz : z ∈ Set.range f
    · obtain ⟨w,rfl⟩ := hz
      rw [he]
      exact (h _ w.2.property).distort hR ha hC.le (fun i j => (hF w.1).2.2 _ _)
    rw [show V z = 0 from Function.extend_apply' _ _ z hz]
    exact Envelope.zero _ _ _ (enlarged_pos a hC).le _
  have hy' (i) : y i ∈ domain M R :=
    Finset.mem_product.mpr ⟨Critical.Cut.box_subset (Nat.le_mul_of_pos_left _ (by omega)) (hy.1 i),
      Finset.mem_univ _⟩
  exact place_mass hR (count p R hd) hf (fun j => (hF j).1)
    (place_mem hy' (fun j => (hF j).2.1)) (fun _ => hφ _) (fun _ => hφ _)
    (fun w => (congrArg φ (he w).symm).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
