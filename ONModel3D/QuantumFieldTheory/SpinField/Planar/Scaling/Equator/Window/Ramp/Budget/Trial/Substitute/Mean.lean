module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Rejection

/-! The fresh sign pair is screened by the same wall as the true
inner angles. Its affine law determines the two means exactly. -/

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

open Magnetic (Entry Inside fresh prediction)

private theorem bit_measurable {f g : Sample → Fin 2 → ℝ}
    (hf : ∀ i, Measurable fun p => f p i) (hg : ∀ i, Measurable fun p => g p i) :
    Measurable (fun p => bitCost (f p) (g p)) := by
  have hl {u : Sample → Fin 2 → ℝ} (hu : ∀ i, Measurable fun p => u p i)
      (y : Relay.Bit) : Measurable (fun p => Relay.law (u p) y) :=
    measurable_const.add (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hu i))
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun y _ => ?_
  exact (((hl hf y).mul ((hl hf y).log.sub (hl hg y).log)).sub (hl hf y)).add (hl hg y)

namespace Frame

variable (s : Frame ν U P L Z D A) (w : Screen U P Z A) {j : Tag}

include s

/-- The two coordinates of a trial inside the outer wall have a common
posterior prediction for both terminal histories. -/
theorem same_prediction (X : ℝ) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      prediction ν X U (L ∪ P ∪ Z) D A (fill Z (p,z)) j =
        prediction ν X U (L ∪ Z) D A (fill Z (p,z)) j := by
  have hs := hj.trans w.cover
  have hi : Inside w.V (Magnetic.fresh {j}) :=
    Magnetic.inside_fresh.mpr fun k hk => by rw [mem_singleton.mp hk]; exact hj
  let f := fun p => prediction ν X U (L ∪ Z ∪ P) D A p j
  let g := fun p => prediction ν X U (L ∪ Z) D A p j
  let c := fun p => bitCost (f p) (g p)
  obtain ⟨i,h⟩ := Magnetic.cmi_bitCost s.before.window X s.target s.before.enlarged
    s.before.white s.before.trial hs hn
  rw [w.zero s.region X s.history s.target s.before.white hi] at h
  have hm : Measurable c := bit_measurable (fun _ => Magnetic.measurable_prediction ..)
    (fun _ => Magnetic.measurable_prediction ..)
  have hc : 0 ≤ c :=
    fun _ => bitCost_nonneg (fun _ => Magnetic.prediction_bound ..)
    (fun _ => Magnetic.prediction_bound ..)
  have hz : ∀ᵐ p ∂Magnetic.law ν X A, c p = 0 :=
    (integral_eq_zero_iff_of_nonneg hc i).mp h.symm
  have he : L ∪ P ∪ Z = L ∪ Z ∪ P := by ac_rfl
  have ho : On (L ∪ P ∪ Z) D A c := by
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

namespace Setting

variable (s : Setting ν U J P W L Z D A) (w : Screen U P Z A) {j : Tag}

include s

theorem same_prediction (X : ℝ) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      prediction ν X U (L ∪ P ∪ Z) D A (fill Z (p,z)) j =
        prediction ν X U (L ∪ Z) D A (fill Z (p,z)) j :=
  s.frame.same_prediction w X hj hn

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
