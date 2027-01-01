module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Series

/-! Cancel the actual insertion radius and recover every tested shell integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Annulus

variable {κ P J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {σ : P × ℕ → Family}
    {Z : Set ((P × ℕ) × Point 2)} {p : P} {I : Family → Point 2 → J}
    {f : ℕ → J} {a : J}

def lifted (I : Family → Point 2 → J) (w : Family) (g : Sphere) : J :=
  g.2.val^3 • I w g.1

theorem Integrates.scalar (h : Integrates F N σ Z p (lifted I) f a) (μ : Dual ℝ J) :
    (∀ n, IntegrableOn (fun y => μ (f n * I (σ (p,n)) y)) {y | ((p,n),y) ∈ Z}) ∧
    HasSum (fun n => ∫ y in {y | ((p,n),y) ∈ Z}, μ (f n * I (σ (p,n)) y)) (μ a) := by
  have he (n : ℕ) (y : Point 2) :
      ((F.around N.fine (σ (p,n)) y).2.val^3)⁻¹ *
        μ (f n * lifted I (σ (p,n)) (F.around N.fine (σ (p,n)) y)) =
        μ (f n * I (σ (p,n)) y) := by
    rw [lifted,mul_smul_comm,map_smul,smul_eq_mul,inv_mul_cancel_left₀
      (pow_ne_zero _ (F.around N.fine (σ (p,n)) y).2.property.ne')]
    rfl
  simpa only [he] using h μ

theorem Integrates.total [FiniteDimensional ℝ J]
    (h : Integrates F N σ Z p (lifted I) f a) (hu : ∀ n, IsUnit (f n)) (n : ℕ) :
    Total {y | ((p,n),y) ∈ Z} (I (σ (p,n)))
      (Annulus.total {y | ((p,n),y) ∈ Z} (I (σ (p,n)))) := by
  refine total_spec fun μ => ?_
  obtain ⟨v,hv⟩ := hu n
  have hi := (h.scalar (μ.comp (LinearMap.mul ℝ J (↑(v⁻¹) : J)))).1 n
  rw [← hv] at hi
  change IntegrableOn (fun y => μ (↑(v⁻¹) * ((v : J) * I (σ (p,n)) y))) _ at hi
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using hi

theorem Integrates.sums [FiniteDimensional ℝ J]
    (h : Integrates F N σ Z p (lifted I) f a) (hu : ∀ n, IsUnit (f n)) :
    Sums (fun n => f n * Annulus.total {y | ((p,n),y) ∈ Z} (I (σ (p,n)))) a := by
  intro μ
  refine (h.scalar μ).2.congr_fun fun n => ?_
  exact (h.total hu n (μ.comp (LinearMap.mul ℝ J (f n)))).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
