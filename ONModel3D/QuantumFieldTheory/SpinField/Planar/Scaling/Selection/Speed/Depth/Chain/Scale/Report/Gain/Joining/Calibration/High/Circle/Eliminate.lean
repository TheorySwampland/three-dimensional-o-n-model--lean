module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Action

/-! The same list of real roots can be used for every state.
Apply the corresponding differences in time or to the initial
coordinate of the orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_append kill_map)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def remove (T : X →L[ℝ] X) : List ℝ → X →L[ℝ] X
  | [] => 1
  | c::l => (remove T l).comp (T - c • 1)

theorem remove_cons (T : X →L[ℝ] X) (l : List ℝ) (c : ℝ) (x : X) :
    remove T (c::l) x = remove T l (T x - c • x) := rfl

theorem remove_append (T : X →L[ℝ] X) (l r : List ℝ) (x : X) :
    remove T (l++r) x = remove T r (remove T l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih => exact ih _

theorem kill_power (T : X →L[ℝ] X) (l : List ℝ) (x : X) :
    kill l (fun j => (T^j) x) = fun j => (T^j) (remove T l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    have he : diff c (fun j => (T^j) x) = fun j => (T^j) (T x - c • x) := by
      funext j
      rw [diff,pow_succ,map_sub,map_smul]
      rfl
    rw [kill,he,ih,remove_cons]

theorem removes (T : X →L[ℝ] X) {l : List ℝ} (h : remove T l = 0) (x : X) :
    kill l (fun j => (T^j) x) = 0 := by
  rw [kill_power,h]
  funext j
  exact map_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
