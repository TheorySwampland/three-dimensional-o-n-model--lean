module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Rule

/-! Four magnetic gauges and the chain weights are powers of the same
character. This also identifies the scalar in the refinement rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period
open Letter.Period.Magnetic.Germ
open Flow.Room (SoundAt tag)

variable {κ ι J : Type} [CommRing J] [Algebra ℝ J] [Fintype ι] [DecidableEq ι]
    {F : Frame κ} {o : F.Tables} {u : Wide} {V : Family → ℝ}
    (x : (ι → ℝ) → Table.Map F.Tone) (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (χ : ℝ → J)
    (hV : Steady F.cost F.period_pos o V)

def Gauged (u : Wide) : Prop :=
  ∀ m, (∀ j, F.fee (F.gaugePair m j) ≤ F.bound) →
    ∀ hn, π (read o u x D M (F.gauge hV m hn) ()) = χ (F.period^m)

variable {x D M π χ hV}
    (hg : Gauged x D M π χ hV u) (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

local notation "R₀" => Separated.Quotient D M

include hg hx h₀ in
theorem Gauged.power (m : ℕ) (hp : ∀ j, F.fee (F.gaugePair m j) ≤ F.bound)
    (hn : bounded ((F.couples o m).form V) 1 ≠ 0)
    (hb : |(F.finer m).val| * ‖bounded ((F.gauge hV m hn).form V) ()‖ < 1) (n : ℕ) :
    algebraMap ℝ J ((F.finer m).val⁻¹^n) *
      π (read o u x D M (F.climb hV m hn hb) n) = χ (F.period^m)^(n+1) := by
  have ht := first hV m hn hb hx h₀ (Mark.Trace.jet D M) n
  rw [Mark.Trace.const_mul _ _ (analytic o u hx h₀ (F.climb hV m hn hb) n)] at ht
  have he := congrArg π ht
  rw [map_mul,AlgHom.commutes,map_pow π] at he
  rw [show (F.finer m).val = (F.period^m)⁻¹ from rfl,inv_inv,← hg m hp hn]
  exact he

variable [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {τ : Type} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {s : F.Solvable τ N r o V}
    (h : Gauged x D M π χ s.steady u) (hp : F.Paid N F.bound)

include h hp

theorem Gauged.soft : π (read o u x D M s.motor.soft ()) = χ (F.period^N.soft) :=
  h N.soft hp.soft s.soft

theorem Gauged.link : π (read o u x D M s.motor.link ()) = χ (F.period^N.apart) :=
  h N.apart hp.apart s.apart

include hx h₀

set_option maxHeartbeats 600000 in
theorem Gauged.first (n : ℕ) : π (factor u x D M s.motor.first n) = χ F.ratio.val^(n+1) := by
  have ht := Density.first s.steady F.long s.long s.long' hx h₀ (Mark.Trace.jet D M) n
  refine (congrArg π ht).trans ((map_pow π _ _).trans ?_)
  exact congrArg (· ^ (n+1)) (h F.long hp.long s.long)

set_option maxHeartbeats 600000 in
theorem Gauged.zeroth (n : ℕ) : π (factor u x D M s.motor.zeroth n) = χ F.ratio.val^n := by
  have ht := Density.zeroth s.steady hx h₀ (Mark.Trace.jet D M) s.long s.long' n
  refine (congrArg π ht).trans ((map_pow π _ _).trans ?_)
  exact congrArg (· ^ n) (h F.long hp.long s.long)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
