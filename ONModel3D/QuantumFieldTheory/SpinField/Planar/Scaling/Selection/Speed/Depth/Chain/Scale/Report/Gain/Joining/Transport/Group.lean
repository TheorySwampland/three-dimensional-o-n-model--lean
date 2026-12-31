module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Projection

/-! Read the finite group projection on one box before changing laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Symmetric Respects average)
open Spin (carryWord)
open Meet.Reading (event measurable_event)

variable {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {Z : Hilbert q} {f : Word A n → ℝ}

theorem integral_reading (hp : ∀ S x, 0 < entries p S x)
    (V : Hilbert p) (r : ℕ) (y : Word A r) :
    (∫ z in event (box r) y, V z ∂p.toMeasure) = entries p (box r) y * reading hp r V y := by
  rw [reading,(Hilbert.sample p hp).weighted_average]
  exact (L2.inner_indicatorConstLp_one (measurable_event (box r) y)
    (measure_ne_top _ _) V).symm

theorem projected_reading (h : Symmetric β p) (hK : Respects β K)
    (hp : ∀ S x, 0 < entries p S x) (V : Hilbert p) (r : ℕ) :
    reading hp r (h.projection hK V) = average β (fun n => reading hp n V) r := by
  funext y
  rw [Tier.average_apply,h.project,reading,map_smul,map_sum,smul_eq_mul]
  refine congrArg (fun t : ℝ => (Fintype.card Group3:ℝ)⁻¹ * t) (sum_congr rfl fun a _ => ?_)
  apply mul_left_cancel₀ (hp (box r) y).ne'
  change entries p (box r) y * reading hp r ((h.action hK).operator a⁻¹ V) y = _
  rw [← integral_reading,(h.action hK).integral_event,h.pattern,integral_reading hp,h.mass]

theorem projected_column (h : Symmetric β p) (hK : Respects β K)
    (hp : ∀ S x, 0 < entries p S x) (q : Letters A) (n : ℕ) (Y : ℝ)
    (V : Hilbert p) (a : Group3) (y : Word A n) :
    column q hp n Y (h.projection hK V) (carryWord β a n y) =
      column q hp n Y (h.projection hK V) y := by
  unfold column
  rw [projected_reading h hK]
  exact Spin.bounded_carry Y a (Tier.average_carry β _ n a) y

theorem project_expand (h : Symmetric β p) (hK : Respects β K)
    (hf : ∀ a y, f (carryWord β a n y) = f y) :
    h.projection hK ((Hilbert.tests p).expand (box n) f) =
      (Hilbert.tests p).expand (box n) f := by
  have he (a : Group3) :
      (h.action hK).operator a⁻¹ ((Hilbert.tests p).expand (box n) f) =
        (Hilbert.tests p).expand (box n) f := by
    rw [Meet.Restart.Layer.Cubic.operator_expand]
    refine congrArg _ (funext fun y => ?_)
    rw [Function.comp_apply,h.pattern,hf]
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  rw [h.project]
  simp only [he,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hc.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
