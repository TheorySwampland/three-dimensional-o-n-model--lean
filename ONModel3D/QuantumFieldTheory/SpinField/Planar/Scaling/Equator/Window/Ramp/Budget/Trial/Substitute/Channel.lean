module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Continuous

/-! Both wall priors are passed through identical inner-angle and
magnetic channels. The common channels are computed with the terminal
unobserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open Magnetic (nextDensity prediction)

variable {Q : Finset Site} {j : Tag}

/-- Inner true-angle density after the outer wall has taken value z. -/
def inner (ν : Channel.State) (X : ℝ) (U L Z Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) (z : Pattern 2 Z) :=
  nextDensity ν X U (L ∪ Z) D A (fill Z (p,z)) Q

/-- Trial response evaluated after the same wall update. -/
def trialResponse (ν : Channel.State) (X : ℝ) (U L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (j : Tag) (p : Sample) (z : Pattern 2 Z) :=
  prediction ν X U (L ∪ Z) D A (fill Z (p,z)) j

namespace History

variable (h : History ν U L Z D A)

theorem inner_out (X : ℝ) (hz : Disjoint Z Q) (p : Sample) :
    (h.prior X p).out (inner ν X U L Z Q D A p) = nextDensity ν X U L D A p Q :=
  funext (Magnetic.average_nextDensity ν X D A p h.next hz)

theorem trial_mean (X : ℝ) (j : Tag) (p : Sample) :
    (h.prior X p).mean (trialResponse ν X U L Z D A j p) = prediction ν X U L D A p j :=
  funext (Magnetic.average_prediction ν X D A p h.next j)

end History

namespace Frame

variable (s : Frame ν U P L Z D A) (w : Screen U P Z A)

theorem inner_out (X : ℝ) (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) :
    ∀ᵐ p ∂Magnetic.law ν X A,
      (s.after.prior X p).out (inner ν X U L Z Q D A p) =
        nextDensity ν X U (L ∪ P) D A p Q := by
  have hd := (subset_sdiff.mp hq).2
  have hz : Disjoint Z Q := hd.symm.mono_left (subset_union_right.trans subset_union_left)
  filter_upwards [s.same_density w X hq hi] with p he
  rw [← s.after.inner_out X hz p]
  funext x
  apply integral_congr_ae
  filter_upwards [he] with z he'
  exact congrArg (fun f : Pattern 2 Q → ℝ => (s.after.prior X p).d z * f x) he'.symm

theorem trial_mean (X : ℝ) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A) :
    ∀ᵐ p ∂Magnetic.law ν X A,
      (s.after.prior X p).mean (trialResponse ν X U L Z D A j p) =
        prediction ν X U (L ∪ P) D A p j := by
  filter_upwards [s.same_prediction w X hj hn] with p he
  rw [← s.after.trial_mean X j p]
  funext i
  apply integral_congr_ae
  filter_upwards [he] with z he'
  exact congrArg (fun f : Fin 2 → ℝ => (s.after.prior X p).d z * f i) he'.symm

end Frame

namespace Setting

variable (s : Setting ν U J P W L Z D A) (w : Screen U P Z A)

theorem inner_out (X : ℝ) (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) :
    ∀ᵐ p ∂Magnetic.law ν X A,
      (s.after.prior X p).out (inner ν X U L Z Q D A p) =
        nextDensity ν X U (L ∪ P) D A p Q :=
  s.frame.inner_out w X hq hi

theorem trial_mean (X : ℝ) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A) :
    ∀ᵐ p ∂Magnetic.law ν X A,
      (s.after.prior X p).mean (trialResponse ν X U L Z D A j p) =
        prediction ν X U (L ∪ P) D A p j :=
  s.frame.trial_mean w X hj hn

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
