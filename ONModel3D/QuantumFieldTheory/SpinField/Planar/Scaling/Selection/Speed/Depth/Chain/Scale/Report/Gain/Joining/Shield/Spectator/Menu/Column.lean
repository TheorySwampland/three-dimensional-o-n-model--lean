module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Span

/-! Use the fixed coefficients of a menu relation at every nearby table.
This gives one analytic difference before the choice of the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Signal Column)
open Acceleration.Support (Space toSlot)
open Slot (scale pairing)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial.Window (shrink)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Report (Grading colors vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u σ C T : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} {X : Supply κ Q Δ p d u η}
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val} {ℓ m j i b k : ℕ}
    (z : Column X s h hw (scale X.F ℓ).val m j i b k C T)
    (D : Grading X.F m) (hv : (scale X.F ℓ).val/2 < 1/2)

local notation "r" => Subtype.val (scale X.F ℓ)
local notation "Q₀" => word ℓ D h.upper h.fit.one θ (s.input b)
local notation "Z" => colors s.mark (s.input b)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

theorem mobile_column (hY : ∑ a, s.input b a = vacuum X.F u θ)
    (hc : ∀ a, clearance X.F r m j i (X.F.ends.inner a))
    (he : r/(width m:ℝ)*X.F.ratio.val^k = (scale X.F i).val) (hk : k ≠ 0)
    (x : low Q Δ p) :
    ∃ f : Table.Map X.F.Tone → Space X.F (r/2) r {0}, AnalyticAt ℝ f s.R.base ∧
      f s.R.base = z.source x - ∑ w, z.Y.probe w x • Q₀ w ∧
      ∀ v, Invariant X.F (Flow.value X.F.cost X.F.period_pos (X.F.put X.o θ.width v) θ.width) →
      (∀ O, Mark.Book.Remote X.F O → ∀ c,
        pairing h.fit.one h.upper θ O X.o v (shrink h k (Z c)) =
          pairing h.fit.one h.upper θ O X.o v (mobileLeg s.R Z k v c)) →
      ∀ W, Exterior X.F (r/2) W →
        pairing h.fit.one hv θ W X.o v (toSlot r (f v)) = 0 := by
  obtain ⟨c,hc'⟩ := column_relation z Q₀ x
  let f := fun v => ∑ a, c a • (mobileGraph ℓ s h z.size (z.fits a) b k v -
    ∑ w, s.weight r m j i b k (X.F.ends.inner a) w • Q₀ w)
  refine ⟨f,?_,?_,?_⟩
  · exact Finset.analyticAt_fun_sum _ fun a _ => (analyticAt_const (v := c a)).fun_smul
      ((mobileGraph_analytic ℓ s h z.size (z.fits a) b k).fun_sub analyticAt_const)
  · simpa only [f,mobileGraph_base ℓ s h z.size _ b hk] using hc'
  intro v hi hr W hW
  let O := (pairing h.fit.one hv θ W X.o v).comp (toSlot r)
  change O (f v) = 0
  unfold f
  rw [map_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [map_smul,map_sub,map_sum]
  refine smul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  refine (mobileGraph_value ℓ D s h hv z.size (z.fits a) (hc a) he hY X.o v hi hr W hW).symm.trans ?_
  exact sum_congr rfl fun w _ => by
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
