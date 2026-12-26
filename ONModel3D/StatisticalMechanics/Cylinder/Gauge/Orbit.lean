module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Covariance

/-! Stabilizer averages of a direction-corrected two-layer test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

variable {C : ℝ} {F : Layer N L × Layer N L → ℝ}

def pairTurn (g : GroupO N) (z : Layer N L × Layer N L) :=
  (turn L g z.1, turn L g z.2)

theorem pairTurn_mul (g k : GroupO N) (z : Layer N L × Layer N L) :
    pairTurn (g*k) z = pairTurn g (pairTurn k z) := by
  simp only [pairTurn, Spectral.turn_mul]

theorem measurable_pairTurn {Ω : Type*} [MeasurableSpace Ω] {g : Ω → GroupO N}
    {z : Ω → Layer N L × Layer N L} (hg : Measurable g) (hz : Measurable z) :
    Measurable fun x => pairTurn (g x) (z x) :=
  (Facing.measurable_turn_pair N L _ _ hg hz.fst).prodMk
    (Facing.measurable_turn_pair N L _ _ hg hz.snd)

open Classical in
def test (F : Layer N L × Layer N L → ℝ) (z : Layer N L × Layer N L) :=
  if layerMean z.1 = 0 then 0 else F (pairTurn (adjust (normal z.1)) z)

def average (F : Layer N L × Layer N L → ℝ) (z : Layer N L × Layer N L) :=
  ∫ h : H N, test F (pairTurn h.val z) ∂haar (H N)

theorem measurable_test (hF : Measurable F) : Measurable (test F) := by
  classical
  exact Measurable.ite ((continuous_mean.comp continuous_fst).measurable
    (measurableSet_singleton _)) measurable_const
    (hF.comp (measurable_pairTurn ((measurable_adjust N).comp
      (measurable_normal.comp measurable_fst)) measurable_id))

theorem norm_test (hc : 0 ≤ C) (hb : ∀ z, ‖F z‖ ≤ C) (z : Layer N L × Layer N L) :
    ‖test F z‖ ≤ C := by
  unfold test
  split
  · exact norm_zero.le.trans hc
  exact hb _

theorem measurable_average (hF : Measurable F) : Measurable (average F) := by
  have h : StronglyMeasurable fun p : (Layer N L × Layer N L) × H N =>
      test F (pairTurn p.2.val p.1) :=
    ((measurable_test hF).comp (measurable_pairTurn
      (measurable_subtypeVal.comp measurable_snd) measurable_fst)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem norm_average (hc : 0 ≤ C) (hb : ∀ z, ‖F z‖ ≤ C) (z : Layer N L × Layer N L) :
    ‖average F z‖ ≤ C := by
  unfold average
  refine (norm_integral_le_of_norm_le_const (C := C)
    (ae_of_all _ fun _ => norm_test hc hb _)).trans_eq ?_
  rw [probReal_univ, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end
