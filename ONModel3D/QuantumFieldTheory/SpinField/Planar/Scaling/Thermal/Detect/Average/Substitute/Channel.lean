module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Wall

/-! Both wall priors are passed through identical inner-angle and
magnetic channels, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}


namespace Frame
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Frame

variable (s : Frame β ν U P L Z D A) (w : Screen U P Z A) {j : Magnetic.Tag}

include s

/-- The two coordinates of a trial inside the outer wall have a common
posterior prediction for both terminal histories. -/
theorem same_prediction (X : ℝ) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      Magnetic.prediction β ν X U (L ∪ P ∪ Z) D A (Magnetic.fill Z (p,z)) j =
        Magnetic.prediction β ν X U (L ∪ Z) D A (Magnetic.fill Z (p,z)) j := by
  have hs := hj.trans w.cover
  have hi : Magnetic.Inside w.V (Magnetic.fresh {j}) :=
    Magnetic.inside_fresh.mpr fun k hk => by rw [mem_singleton.mp hk]; exact hj
  let f := fun p => Magnetic.prediction β ν X U (L ∪ Z ∪ P) D A p j
  let g := fun p => Magnetic.prediction β ν X U (L ∪ Z) D A p j
  let c := fun p => bitCost (f p) (g p)
  obtain ⟨i,h⟩ := Magnetic.cmi_bitCost s.before.window X s.target s.before.enlarged
    s.before.white s.before.trial hs hn
  rw [(Screen.zero w) s.region X s.history s.target s.before.white hi] at h
  have hm : Measurable c := bit_measurable (fun _ => Magnetic.measurable_prediction ..)
    (fun _ => Magnetic.measurable_prediction ..)
  have hc : 0 ≤ c :=
    fun _ => bitCost_nonneg (fun _ => Magnetic.prediction_bound ..)
    (fun _ => Magnetic.prediction_bound ..)
  have hz : ∀ᵐ p ∂Magnetic.law ν X A, c p = 0 :=
    (integral_eq_zero_iff_of_nonneg hc i).mp h.symm
  have he : L ∪ P ∪ Z = L ∪ Z ∪ P := by ac_rfl
  have ho : Magnetic.On (L ∪ P ∪ Z) D A c := by
    rw [he]
    intro p q h₁ h₂ h₃
    have hu : ∀ i ∈ L ∪ Z, p.1.1 i = q.1.1 i :=
      fun i hy => h₁ i (mem_union_left _ hy)
    exact congrArg₂ bitCost (funext fun k =>
      Magnetic.prediction_on ν X _ s.before.white s.before.trial hs k p q h₁ h₂ h₃)
      (funext fun k =>
        Magnetic.prediction_on ν X _ s.before.white s.before.trial hs k p q hu h₂ h₃)
  filter_upwards [s.after.fiber hm ho hz] with p hp
  rw [he]
  filter_upwards [hp] with z hzero
  exact bitCost_zero (fun _ => Magnetic.prediction_bound ..)
    (fun _ => Magnetic.prediction_bound ..) hzero

end Frame

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}


variable {Q : Finset Site} {j : Magnetic.Tag}

variable (β) in
/-- Inner true-angle density after the outer wall has taken value z. -/
def inner (ν : Channel.State) (X : ℝ) (U L Z Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) (z : Pattern 2 Z) :=
  Magnetic.nextDensity β ν X U (L ∪ Z) D A (Magnetic.fill Z (p,z)) Q

variable (β) in
/-- Trial response evaluated after the same wall update. -/
def trialResponse (ν : Channel.State) (X : ℝ) (U L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (j : Magnetic.Tag) (p : Magnetic.Sample) (z : Pattern 2 Z) :=
  Magnetic.prediction β ν X U (L ∪ Z) D A (Magnetic.fill Z (p,z)) j

namespace History
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History

variable (h : History β ν U L Z D A)

theorem inner_out (X : ℝ) (hz : Disjoint Z Q) (p : Magnetic.Sample) :
    (h.prior X p).out (inner β ν X U L Z Q D A p) = Magnetic.nextDensity β ν X U L D A p Q :=
  funext (Magnetic.average_nextDensity ν X D A p h.next hz)

theorem trial_mean (X : ℝ) (j : Magnetic.Tag) (p : Magnetic.Sample) :
    (h.prior X p).mean (trialResponse β ν X U L Z D A j p) = Magnetic.prediction β ν X U L D A p j :=
  funext (Magnetic.average_prediction ν X D A p h.next j)

end History

namespace Frame
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Frame

variable (s : Frame β ν U P L Z D A) (w : Screen U P Z A)

theorem inner_out (X : ℝ) (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) :
    ∀ᵐ p ∂Magnetic.law ν X A,
      (s.after.prior X p).out (inner β ν X U L Z Q D A p) =
        Magnetic.nextDensity β ν X U (L ∪ P) D A p Q := by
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
      (s.after.prior X p).mean (trialResponse β ν X U L Z D A j p) =
        Magnetic.prediction β ν X U (L ∪ P) D A p j := by
  filter_upwards [s.same_prediction w X hj hn] with p he
  rw [← s.after.trial_mean X j p]
  funext i
  apply integral_congr_ae
  filter_upwards [he] with z he'
  exact congrArg (fun f : Fin 2 → ℝ => (s.after.prior X p).d z * f i) he'.symm

end Frame

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
