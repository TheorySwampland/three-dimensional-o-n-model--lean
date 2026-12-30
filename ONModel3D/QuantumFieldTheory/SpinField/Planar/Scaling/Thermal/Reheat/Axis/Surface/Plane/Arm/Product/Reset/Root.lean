module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Finite.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Root
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Forecast

/-! Agreement of diagonal operators on the true thermal vacuum
passes both to the forecast and to the split-law root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Critical (Spacing)
open Filter MeasureTheory
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Plane (data)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm.Product.Reset (factor_rest forecast_contract rest_mono)
open UniqueCFT.Entropy (weight_nonneg)
open Collar (predicted)
open scoped Topology

export Planar.Recovery.Plane.Arm.Product.Reset (op_reading op_eq_iff reading_outside)

variable (β : ℕ → Length.Band) (V : Ultrafilter Index)

theorem state_eq_iff (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1) :
    Law.op V f hf (Ultra.vector V (Surface.state β)) = Law.op V g hg (Ultra.vector V (Surface.state β)) ↔
      Tendsto (fun p => ∑ w, Law.mass β p w * (f p w - g p w)^2) V (𝓝 0) :=
  op_eq_iff V (Surface.state β) (fun p => Law.mass β p) (fun _ _ => weight_nonneg _ _) (fun _ _ => rfl) f g hf hg

variable (a : ℕ → Spacing) {X Y : Set ℂ} (hd : Disjoint X Y)

theorem root_eq_iff (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1) :
    Law.op V f hf (Ultra.vector V (Law.root β a X Y hd)) =
        Law.op V g hg (Ultra.vector V (Law.root β a X Y hd)) ↔
      Tendsto (fun p => ∑ w, Law.reference β a X Y p w * (f p w - g p w)^2) V (𝓝 0) :=
  op_eq_iff V (Law.root β a X Y hd) (Law.reference β a X Y) (Law.reference_nonneg β a X Y)
    (fun _ _ => rfl) f g hf hg

include hd in
theorem reference_sum (p : Index) (g : Law.Words p → ℝ)
    (hg : ∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → g x = g y) :
    (∑ w, Law.reference β a X Y p w * g w) = ∑ w, Law.mass β p w * g w := by
  obtain ⟨k, rfl⟩ := factor_rest hg
  rw [Law.reference_symm]
  exact Law.reference_marginal β a Y X p hd.symm k

/-- Agreement on the vacuum passes to the conditional root. -/
theorem root_of_state (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1)
    (hof : Law.Outside V a Y f) (hog : Law.Outside V a Y g)
    (h : Law.op V f hf (Ultra.vector V (Surface.state β)) = Law.op V g hg (Ultra.vector V (Surface.state β))) :
    Law.op V f hf (Ultra.vector V (Law.root β a X Y hd)) =
      Law.op V g hg (Ultra.vector V (Law.root β a X Y hd)) := by
  refine (root_eq_iff β V a hd f g hf hg).mpr (((state_eq_iff β V f g hf hg).mp h).congr' ?_)
  filter_upwards [hof, hog] with p h₁ h₂
  exact (reference_sum β a hd p _ fun x y hxy => by rw [h₁ x y hxy, h₂ x y hxy]).symm

variable {V a}

theorem predicted_bound (D : Set ℂ) {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1) (p : Index)
    (w : Law.Words p) : |predicted β a D f p w| ≤ 1 :=
  Hole.Forecast.forecast_le _ (Law.bits_le a D p) (hf p) _

theorem predicted_outside (V : Ultrafilter Index) (a : ℕ → Spacing) {D E : Set ℂ} (hE : E ⊆ D)
    (f : Law.FunctionSpace) : Law.Outside V a E (predicted β a D f) :=
  .of_forall fun p x y h => predicted_rest β a f p (rest_mono p (fun k hk => by
    rw [Law.mem_bits] at hk ⊢
    exact ⟨hk.1, hE hk.2⟩) h)

/-- Forecasts of diagonals that agree on the vacuum agree there as well. -/
theorem predicted_state (D : Set ℂ) (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (hg : ∀ p w, |g p w| ≤ 1)
    (h : Law.op V f hf (Ultra.vector V (Surface.state β)) = Law.op V g hg (Ultra.vector V (Surface.state β))) :
    Law.op V (predicted β a D f) (predicted_bound β D hf) (Ultra.vector V (Surface.state β)) =
      Law.op V (predicted β a D g) (predicted_bound β D hg) (Ultra.vector V (Surface.state β)) := by
  refine (state_eq_iff β V _ _ _ _).mpr (squeeze_zero (fun p => Finset.sum_nonneg fun w _ =>
    mul_nonneg (weight_nonneg _ _) (sq_nonneg _)) (fun p => ?_) ((state_eq_iff β V f g hf hg).mp h))
  exact forecast_contract (data (Surface.sample (β p.1) p.2.1))
    (Law.bits_le a D p) (f p) (g p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
