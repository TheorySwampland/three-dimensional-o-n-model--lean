module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Shell

/-! A vanishing row gives zero, even with no finite mass bound.
The scalar density on the marked sphere includes its volume factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J P : Type} [CommRing J] [Algebra ℝ J] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    (m : ℕ) (σ : P → Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (A : P → ℝ) (hA : Measurable A) (ha : ∀ p, 0 < A p) (c : Weight P)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (p : P) (hf : ∀ i : Fin r, Fair volume (F.grain m σ Z)
      (fun q => A q.1) F.bound (p,i))

local notation "Y₀" => Set.preimage (Prod.mk p) Z
local notation "R₀" => Separated.Quotient D M

include hx h₀ in
set_option maxHeartbeats 1100000 in
theorem shell_zero (h : ∀ y ∈ Y₀, atPlace u x D M π T E (σ p,F.around m (σ p) y) = 0) :
    row (R := R₀) π T (fun i =>
      read o u x D M (F.denseAt E he m σ hσ Z hZ A hA ha c) (p,i)) = 0 := by
  classical
  by_cases hf : ∀ i : Fin r, Fair volume (F.grain m σ Z) (fun q => A q.1) F.bound (p,i)
  · apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro μ
    have hr := (shell D M π T E he m σ hσ Z hZ A hA ha c hx h₀ p hf
      (H := fun _ => 0) h (fun _ _ => Or.inr rfl) μ).2
    simpa only [map_zero,mul_zero,integral_zero] using hr
  have hz (j : Fin r) : read o u x D M (F.denseAt E he m σ hσ Z hZ A hA ha c) (p,j) = 0 := by
    have hh : ¬ Fair volume (F.grain m σ Z) (fun q => A q.1) F.bound (p,j) :=
      fun hj => hf (fun _ => hj)
    exact unfair D M (covered E m σ hσ c) (c := c.pull Prod.fst measurable_fst)
      rfl (F.measurable_grain m hσ hZ) (hA.comp measurable_fst)
      (fun q => ha q.1) F.bound_nonneg hh
  simp only [row,hz,map_zero,zero_mul,Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
