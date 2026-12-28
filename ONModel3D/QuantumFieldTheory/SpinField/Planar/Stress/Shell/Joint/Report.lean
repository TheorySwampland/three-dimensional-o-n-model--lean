module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Product

/-!
# The output density for a signed insertion

Conditioning on all inputs simultaneously gives an exact product
formula. Its square is the original insertion tested against a
second independent set of input values.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (c : K → Channel I)

def report (W F : Table I) (a : I → Circle) :=
  average W fun b => F b * route c a b

variable {W F H : Table I}

theorem continuous_report (hW : Continuous W) (hf : Continuous F) :
    Continuous (report c W F) := by
  have hc : Continuous (fun p : (I → Circle) × (I → Circle) =>
      F p.2 * route c p.1 p.2 * W p.2) :=
    ((hf.comp continuous_snd).fun_mul (route_cont c)).fun_mul (hW.comp continuous_snd)
  apply Continuous.div_const
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun a b => F b * route c a b * W b) isCompact_univ hc.continuousOn
    fun _ z _ hz => (hz (Set.mem_univ z)).elim)

theorem reads_report (W F : Table I) : Reads (report c W F) (outputs c) := by
  intro a b he
  unfold report
  simp only [fun z => reads_route c z _ _ he]

variable {c}

structure Split (c : K → Channel I) (W F : Table I) : Prop where
  disjoint : DisjointArm c
  positive : Positive W
  test : Continuous F
  transfer : ∀ H, Continuous H → Reads H (outputs c) →
    average W (fun z => F z * H z) =
      ∫ a, H a * average W (fun b => F b * given (outputs c) (inputs c) (density c) a b)
        ∂XY.product I

theorem Split.read (hs : Split c W F) (hh : Continuous H) (hu : Reads H (outputs c)) :
    average W (fun z => F z * H z) =
      ∫ a, H a * report c W F a * view c a ∂XY.product I := by
  rw [hs.transfer H hh hu]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [hs.disjoint.given_eq, report, average,
    show ∀ b, F b * (route c a b * view c a) * W b =
      F b * route c a b * W b * view c a by intro b; ring, integral_mul_const]
  ring

theorem Split.square_le (hs : Split c W F) (hh : Continuous H) (hu : Reads H (outputs c))
    (hb : ∀ z, |H z| ≤ 1) :
    average W (fun z => F z * H z) ^ 2 ≤ average W (fun z => F z * report c W F z) := by
  have hr := continuous_report c hs.positive.cont hs.test
  rw [hs.read hh hu, hs.read hr (reads_report c _ _)]
  simp_rw [← sq]
  exact square (positive_view c).cont (fun z => ((positive_view c).pos z).le)
    hs.disjoint.view_one hr hh hb

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
