module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Halo

/-! The padded word cancels before integration. The same identity applies with arbitrary exterior observations, including the zero test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

variable {p : Root} {a₀ : Wide} {W V : Values} {z f : Table.Map Flow.Family}
    {d : Vector F} {A : Dual F} {L g : Table.Map ℕ}

def integrand (F : Frame κ) (T : Tuning κ) (W V : Values) (d : Vector F)
    (A : Dual F) (L : Table.Map ℕ) (v : SiteAt) :=
  density F T v * localValue F T W V d A L (word F T v.1) (location F T v).2.2

theorem patch_value (h : Ample F T K) (hs : Setup F T u) (hK : 0 ≤ K)
    (hc : 1 ≤ c) (hw : Carrier F u r X p.2.2) (hm : IsPoint p.2.2 p.2.1)
    (ha : a₀.val ≤ p.1.val) (hz : Scalar F a₀ z c W) (hv : Reads F u r X false p.1 f c V)
    (d : Vector F) (A : Dual F) (L : Table.Map ℕ) (n : ℕ) :
    price F false p.1 (word F T (p,n)) *
        patch F T hK (action F T K a₀ hc z d A L f) (p,n) =
      amount c (word F T (p,n)) * ∫ y, integrand F T W V d A L ((p,n),y) := by
  have he := patch_eval h hs hK hw hm (action F T K a₀ hc z d A L f) n
  refine (congrArg (price F false p.1 (word F T (p,n)) * ·) he).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : ((p,n),y) ∈ domain F T
  · have ht := action_value (p := location F T ((p,n),y)) hs hc
      (input h hs hw hm hy) ha hz hv d A L
    have hp := price_pos F false p.1 (word F T (p,n))
    change _ = amount c (word F T (p,n)) *
      (density F T ((p,n),y) * localValue F T W V d A L
        (location F T ((p,n),y)).2.1 (location F T ((p,n),y)).2.2)
    have ha' : (location F T ((p,n),y)).2.1 = word F T (p,n) := rfl
    rw [ha'] at ht
    rw [ha',mul_left_comm (amount ..),mul_left_comm (price ..),padRatio]
    rw [← mul_assoc (price ..),mul_div_cancel₀ _ hp.ne']
    exact congrArg (density F T ((p,n),y) * ·) ht
  simp only [integrand,density,Set.indicator_of_notMem hy,zero_mul,mul_zero]

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
