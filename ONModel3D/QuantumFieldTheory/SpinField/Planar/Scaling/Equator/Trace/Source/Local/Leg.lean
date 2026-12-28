module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

/-! A marked one-step displacement of the spin at a prescribed
site. The absolute value is deferred until the other slots have
already been integrated against their magnetic weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory
open Difference (spike)

variable {n : ℕ} (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Finset Site)
    (W : Fin n → Site → ℝ) (l : Fin n → Fin 2)

def background (i : Fin n) (σ : SpinConfiguration 2) :=
  ∏ k ∈ Finset.univ.erase i, leg B W l k σ

def signal (i : Fin n) (y : Site) :=
  ∫ σ, (σ y).val (l i) * background B W l i σ ∂ν.toMeasure

theorem impulse (i : Fin n) (y d : Site) :
    smear B W (fun x => spike (x i) y * spinMoment ν l (x + Pi.single i d)) =
      (if y ∈ B then W i y else 0) * signal ν B W l i (y + d) := by
  refine (smear_mask B W i (fun z => spike z y)
    (fun x => spinMoment ν l (x + (Pi.single i d : Fin n → Site)))).trans ?_
  rw [moved B _ l (Pi.single i d), signal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he :
      (∏ k ∈ Finset.univ.erase i, ∑ z ∈ B,
        mask W i (fun u => spike u y) k z * (σ (z + (Pi.single i d : Fin n → Site) k)).val (l k)) =
      background B W l i σ := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hn := (Finset.mem_erase.mp hk).1
    simp only [mask, Function.update_of_ne hn, Pi.single_eq_of_ne hn, add_zero, leg]
  rw [he]
  simp [mask, spike, ite_mul, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
