module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Relation

/-! The measured densities give a single uniform integrated estimate for every bounded exterior observation. No uniform bound on the densities themselves is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical NonGaussian Network Network.Flow MeasureTheory Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Network.Eliminate (low)
open Acceleration.Support (Fiber)
open Letter.Period.Magnetic (N)
open Zoom (bareCost bare_high)
open Frontier.Letter.Pairing (complexity)
open Slot (price price_pos)
open Closure (pairing)
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {r α c : ℝ}
    {θ : Wide} {u : ℝ} {O : Set (Point 2)} {Q : FieldLaw 2} {Z : Field 2 → ℝ}

open Network.Mobius.Table (Mesh)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {m : Mesh ν S p Q 1} {Δ d l D H q : ℝ} [FiniteDimensional ℝ (low Q Δ l)]
    {η : Wide} {X : Calibration.High.Supply κ Q Δ l d u η}
    (h : Free.Certificate hν m X D H q c)
    {ℓ : ℕ} (hs : (Slot.scale X.F ℓ).val/2 < 1/2)
    {v : Input X.F (Slot.scale X.F ℓ).val V → Field 2 → ℝ}
    (hv : ∀ w, Free.Measures hν m X D H q O ℓ
      (family X.F (Slot.scale X.F ℓ).property V w) (v w))

include h hv hs in
theorem exterior_bound (θ : Wide)
    (w : Input X.F (Slot.scale X.F ℓ).val V)
    (hz : Measurable[info O] Z) (hb : ∀ ω, |Z ω| ≤ 1) :
    |pairing (normalizedLaw Q) (paid (Slot.scale X.F ℓ).property θ X.m.a v w) Z| ≤
      Real.exp θ.val := by
  have ht : Free.MeasuredAt hν m Δ X.k X.F.ratio.val D H q O
      (Free.data (unitFamily X.F ℓ V w)) (v w) := hv w
  have he := ht.2.2.1.transfer ht.memLp hz hb
  rw [Flow.endpoints_form,Flow.marks_form] at he
  let z := unitFamily X.F ℓ V w
  change |pairing (normalizedLaw Q) (v w) Z| ≤ D ^ z.1 * q ^ Flow.count z.2 at he
  have hh := (mul_le_mul_of_nonneg_left he (pow_nonneg X.m.positive.le (Flow.count z.2))).trans
    (h.rate.high z)
  unfold z at hh
  rw [bareCost,unit_count] at hh
  rw [← mul_le_mul_iff_right₀ (charge_pos θ w),← abs_of_pos (charge_pos θ w),← abs_mul,
    paid_pair,abs_mul,abs_of_pos (pow_pos X.m.positive _),abs_of_pos (charge_pos θ w)]
  exact hh.trans (bare_price (Slot.scale X.F ℓ).property X.valid.fit.one hs θ w)

include h hv hs in
theorem integrals (θ : Wide) {Y : Field 2 → ℝ}
    (hy : MemLp Y 2 (normalizedLaw Q).toMeasure) :
    Closure.Integrals O (normalizedLaw Q)
      (paid (Slot.scale X.F ℓ).property θ X.m.a v) Y := by
  refine ⟨hy,fun w => ?_,Real.exp θ.val,Real.exp_pos _,fun w Z =>
    exterior_bound h hs hv θ w⟩
  have ht : Free.MeasuredAt hν m Δ X.k X.F.ratio.val D H q O
      (Free.data (unitFamily X.F ℓ V w)) (v w) := hv w
  exact ht.memLp.const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
