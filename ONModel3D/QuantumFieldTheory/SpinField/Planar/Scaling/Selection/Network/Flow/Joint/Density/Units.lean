module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Cancel

/-! Match the continuous insertion and enumerate every point of a plain diagram exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [MeasurableSpace κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ} (A : Motor F N r o)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (ha : Room.Ample F N F.bound) (hf : Fit F)

open scoped Classical
open Annulus (Total)

omit [MeasurableSpace κ] in
theorem Integral.total {w : Family} {I : Family → Point 2 → J} {S : Set (Point 2)} {a : J}
    (h : Integral F N w (lifted I) S a) : Total S (I w) a := by
  intro μ
  have he (y : Point 2) :
      ((F.around N.fine w y).2.val^3)⁻¹ * μ (lifted I w (F.around N.fine w y)) = μ (I w y) := by
    rw [lifted,map_smul,smul_eq_mul,inv_mul_cancel_left₀
      (pow_ne_zero _ (F.around N.fine w y).2.property.ne')]
    rfl
  simpa only [he] using h μ

def pointEquiv (w : Family) (h : Plain w) : Fin w.1 ≃ ↥(pointSet w) where
  toFun i := ⟨i.val,indexed.mpr ⟨i.isLt,by rw [Room.slot_eq w i 0,h]⟩⟩
  invFun n := ⟨n.val,(indexed.mp n.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem point_tip (w : Family) (h : Plain w) (i : Fin w.1) :
    tipAt w ((pointEquiv w h) i).val = root w (w.2 i) := by
  change root w (slot w (Nat.pair i.val 0)) = _
  rw [Room.slot_eq]

variable [Fintype κ] [DiscreteMeasurableSpace κ]
local notation "A₀" => result D M π T u x

include ha hf hx h₀ in
theorem plain_touches {w : Family} (hw : Room.Proper F w) (h : Plain w) (q : Sphere) :
    A₀ A.touches (w,q) = ∑ i : Fin w.1, A₀ A.touch (root w (w.2 i)) := by
  rw [touches D M π T A hx h₀ ha hf (w,q) hw]
  symm
  refine Fintype.sum_equiv (pointEquiv w h) _ _ fun i => ?_
  exact congrArg (A₀ A.touch) (point_tip w h i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
