module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Full

/-! Local estimates for the residual characteristic function.
Only the three strong legs are bounded by free-state correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)
open MeasureTheory NearLeg NearLeg.Mirror
open NearLeg.Label (Location Layout zone localSites far_ne)
open Dipole.Label (Far)
open Encounter

open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial)

structure Interior (ν : ProbabilityMeasure (SpinConfiguration 2)) (J : State)
    (A : Finset Site) : Prop where
  lower : ∀ x ∈ A, ∀ y ∈ A, twoPoint ν (x-y)/2 ≤ J.pair x y
  pair : ∀ x ∈ A, ∀ y ∈ A, J.pair x y ≤ twoPoint ν (x-y)
  visit : ∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ A, J.visit x u v ≤ Bridge.fourPoint ν x x u v
  source : ∀ X Y, (∀ z ∈ X++Y, z ∈ A) → ∀ u ∈ A, ∀ v ∈ A,
    J.read (Weak.source X Y u v) ≤ Dipole.corr ν (Weak.source X Y u v)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State} {A : Finset Site}
  {X Y : List Site} {w t : Site} {D r m : ℕ} {a V C H : ℝ} {f : Site → Site}

theorem Interior.support (h : Interior ν J A) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length ≤ m) (hx : ∀ z ∈ X, z ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (hd : axial ν (D*r) ≤ small m * axial ν r) :
    (axial ν r / 4)^X.length ≤ J.read (pad f X) := by
  have hp (z) (hz : z ∈ X) := List.mem_append_left Y hz
  refine pad_lower (Threshold.axial_pos hν _) (List.nodup_append.mp s.nodup).1 hm
    (fun z hz => ?_) (fun z hz y hy => ?_) (fun z hz y hy he => ?_)
    (fun z hz y hy he => ?_)
  · rw [← (ho z hz).value hν]
    exact h.lower z (hx z hz) _ (hf z hz)
  · exact (h.pair z (hx z hz) _ (hf y hy)).trans
      (magnetic hν (s.inward (hp _ hy) (hp _ hz) (ho _ hy)).symm)
  · exact (h.pair z (hx z hz) y (hx y hy)).trans
      (magnetic hν ((s.apart (hp _ hz) (hp _ hy) he).mono (by omega)))
  exact (h.pair _ (hf z hz) _ (hf y hy)).trans
    ((magnetic hν (s.other (hp _ hz) (hp _ hy) (ho z hz).dist.le (ho y hy).dist.le he)).trans hd)

theorem Interior.weak (h : Interior ν J A) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length+Y.length = m) (hb : X.length = Y.length+1)
    (hx : ∀ z ∈ X++Y, z ∈ A) (ht : t ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (hd : axial ν (D*r) ≤ small m * axial ν r)
    (hg : Full ν m D C) (hc : 1 ≤ C) (ha : 0 ≤ a)
    (hv : 72 * amplitude ν (r/4) ≤ V) (hh : 0 ≤ H)
    (hw : ∀ z ∈ X, a * J.pair z w ≤ H)
    (hw' : ∀ x ∈ X, ∀ z ∈ X, a * J.visit x w (f z) ≤ V * H) :
    a * J.read (Weak.source X Y w t) ≤ overhead m * C * V^m * H := by
  have hp (z) (hz : z ∈ X) := List.mem_append_left Y hz
  have hs (z) (hz : z ∈ X) := hx z (hp z hz)
  have hA := amplitude_pos hν (r/4)
  have hr : Receiver J f X w a (axial ν r) V H := by
    refine ⟨ha,Threshold.axial_pos hν _,by linarith,hh,?_,?_,hw,hw'⟩
    · intro z hz y hy
      exact (h.pair z (hs z hz) _ (hf y hy)).trans
        (magnetic hν (s.inward (hp _ hy) (hp _ hz) (ho _ hy)).symm)
    intro x h₁ y h₂ z h₃
    refine (h.visit _ (hs x h₁) _ (hf y h₂) _ (hf z h₃)).trans
      ((local_upper hν (s.inward (hp _ h₂) (hp _ h₁) (ho _ h₂))
        (s.inward (hp _ h₃) (hp _ h₁) (ho _ h₃))).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Threshold.axial_nonneg hν _)
  exact price hr (by linarith) (by omega) (by omega)
    (h.support hν s (by omega) hs hf ho hd)
    (fun z hz => (h.source X Y hx _ (hs z hz) _ ht).trans (hg.center hν s hm hb hv hz))
    (fun z hz => (h.source X Y hx _ (hf z hz) _ ht).trans
      (hg.auxiliary hν s hm hb hv hz (ho _ hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
