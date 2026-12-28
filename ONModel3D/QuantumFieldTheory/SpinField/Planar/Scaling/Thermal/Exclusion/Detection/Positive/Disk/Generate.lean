module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Factors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Reverse

/-! Angular approximation in a physical frame. Density of the
readings on the vacuum transfers to any physical representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask)
open Disk.Cone (Realizes Member Separates)

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {P : Fiber} {F : Frame P l} {w : ι → State} {z : P.E}

/-- Approximation using interior magnetic events and arbitrary
continuous exterior observables applied to the vacuum. -/
def Represents (F : Frame P l) (S : ∀ i, Mask (d i)) (w : ι → State) : Prop :=
  ∀ ε > (0:ℝ), ∃ (m : ℕ) (b : ∀ i, Bin (S i) (Fin m)), Magnetic F b ∧
    ∀ᶠ i in l, ∃ U : Fin m → Exterior (d i), dist (w i) ((b i).blend U origin) ≤ ε

/-- Interior magnetic events together with the exterior angles
generate the physical space on the vacuum. -/
def Generates (F : Frame P l) (S : ∀ i, Mask (d i)) : Prop :=
  Dense {z : P.E | ∃ w, Realizes F w z ∧ Represents F S w}

theorem Generates.represents (hg : Generates F S) (hw : Member F w) : Represents F S w := by
  obtain ⟨x,hx⟩ := hw
  intro ε he
  obtain ⟨y,⟨v,hy,hv⟩,hxy⟩ := Metric.mem_closure_iff.mp (hg x) (ε/2) (half_pos he)
  obtain ⟨m,b,hm,hb⟩ := hv (ε/2) (half_pos he)
  have ht : Tendsto (fun i => dist (w i) (v i)) l (𝓝 (dist x y)) := by
    have ht := (hx.add (hy.scale (-1))).norm
    have hn (a : State) : (-1:ℝ) • a = -a := neg_one_smul ℝ a
    simpa only [dist_eq_norm,hn,neg_one_smul,← sub_eq_add_neg,LinearIsometry.norm_map] using ht
  refine ⟨m,b,hm,?_⟩
  filter_upwards [ht.eventually_le_const hxy,hb] with i hi hu
  obtain ⟨U,hu⟩ := hu
  exact ⟨U,(dist_triangle _ (v i) _).trans ((add_le_add hi hu).trans_eq (add_halves _))⟩

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
