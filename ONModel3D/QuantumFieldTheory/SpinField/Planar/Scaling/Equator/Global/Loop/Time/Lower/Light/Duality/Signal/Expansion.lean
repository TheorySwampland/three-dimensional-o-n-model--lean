module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Probe
import Mathlib.Tactic.Ring

/-! # Four independent finite filters for the cylinder marks -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open UniqueCFT.Entropy
open Average.Defect (Layout)
open Light.Slab
open Light.Slab.Cancellation (offsets mem_offsets)


namespace Signal

variable {m H : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ}

private theorem all_slots (f : Inner.Slot → ℂ) :
    ∏ i, f i = f (0,0) * f (1,0) * f (0,1) * f (1,1) := by
  have two (g : ZMod 2 → ℂ) : ∏ i, g i = g 0 * g 1 := by
    rw [← Equiv.prod_comp (ZMod.finEquiv 2).toEquiv g,Fin.prod_univ_two]
    rfl
  rw [Fintype.prod_prod_type]
  simp only [two]
  ring

private theorem reflected_coeff (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (z : ℤ) :
    dual p (Pi.single z 1) = star (p (Pi.single z 1)) := by
  rw [dual_apply]
  congr 2
  funext i
  simp only [Pi.single_apply]
  split <;> simp

private theorem filters (hp : Cancellation m H p) (f : Inner.Slot → ℤ → ℂ) :
    p (f (0,0)) * dual p (f (1,0)) * dual p (f (0,1)) * p (f (1,1)) =
      ∑ j ∈ offsets m, ∑ r ∈ offsets m, ∑ s ∈ offsets m, ∑ t ∈ offsets m,
        (p (Pi.single j 1) * star (p (Pi.single r 1)) * star (p (Pi.single s 1)) *
          p (Pi.single t 1)) *
        (f (0,0) j * f (1,0) r * (f (0,1) s * f (1,1) t)) := by
  rw [hp.finite_sum (f (0,0)),hp.dual.finite_sum (f (1,0)),
    hp.dual.finite_sum (f (0,1)),hp.finite_sum (f (1,1)),mul_assoc,mul_assoc,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [reflected_coeff]
  ring

/-- The four offsets have independent coefficients. Reflection of
exactly one coordinate conjugates the corresponding coefficient. -/
theorem expansion {n : ℕ} (g : Layout) (R : Plate.Probe n) (hp : Cancellation m H p)
    (x : Fin (g.h+1) → Flat.Layer n g.T (2*g.d)) :
    let F := probes g R p
    let f := F.insertion g.T g.d g.h x
    F.value g.T g.d g.h x =
      ∑ j ∈ offsets m, ∑ r ∈ offsets m, ∑ s ∈ offsets m, ∑ t ∈ offsets m,
        (p (Pi.single j 1) * star (p (Pi.single r 1)) * star (p (Pi.single s 1)) *
          p (Pi.single t 1)) *
        (f (0,0) j * f (1,0) r * (f (0,1) s * f (1,1) t)) := by
  dsimp only [Inner.Family.value]
  rw [all_slots]
  exact filters hp ((probes g R p).insertion g.T g.d g.h x)

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
