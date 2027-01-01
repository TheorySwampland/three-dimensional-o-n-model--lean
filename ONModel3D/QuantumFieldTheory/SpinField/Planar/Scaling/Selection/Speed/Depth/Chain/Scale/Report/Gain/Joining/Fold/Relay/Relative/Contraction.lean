module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Slack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Obtain the one-step scalar contraction using the same physical setting as the bounded formal reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}


variable {F₀ G₀ : κ → Menu (↥S → A)} {U : Set Site}
    {r ε H ξ : ℝ} {k : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {t : Fee κ} {χ : ℝ}

set_option maxHeartbeats 1300000 in
theorem Accuracy.contract (h : Accuracy t.ν P z F G F₀ G₀ (δ/2))
    (hν : IsFreeBoundaryState betaChi t.ν) (hm : Measured P t.ν Q)
    (he : Height.Effective e t.ν A₀ C b₀ B m F G)
    (ha : t.A₀ = A₀+1) (hc : t.C₀ = C+1) (hC : 0 ≤ C)
    (hw : Slack κ t.u.M₀ A₀ C b₀ B t.q δ χ)
    (hs : t.u.H*(t.u.Z*t.η*t.u.cap) ≤ δ/2)
    (hB : 1 ≤ B) (hn : 0 < n) (hl : n ≤ m)
    (hx : R.Housed P z n) (hv : R.Uses U)
    (hy : ∀ i, ∀ a, ((G₀ i).p a).Uses Uᶜ)
    (hz : ∀ i, DependsOn (T.recentered P z i) (box (n-1) : Set Site)ᶜ)
    (hr : Residual Q T R P z m t.η) (hp : ∀ y, 0 < Q.charge T y)
    (hf : ∀ i, (F₀ i).Bound t.k t.r ε t.u.cap t.u.H)
    (ht : ∀ i, ∀ a, Residual Q T ((F₀ i).p a) P z m t.η) :
    Scalar.Step (R.reference P z n m) (T.reference P z m (B*m)) t.q t.u.M t.defect
      (Scalar.sweep Q T R (Cut.Lattice.gate e t.ν F G)
        (fun i => (F₀ i).real Q T) (fun j => (G₀ j).row Q R)) := by
  have hu : t.η ≤ t.u.Z*t.η := le_mul_of_one_le_left t.small t.u.error
  have hf' : R.Housed P z m := fun f =>
    (hx f).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hl))
  have hr' := h.matching hν hm (hn.trans_le hl) hB hf' hv hy (TreeJet.Physical.Residual.enlarge hr hu)
    hp hf (fun i a => TreeJet.Physical.Residual.enlarge (ht i a) hu) (t.small.trans hu) t.u.source
    (half_le_self hw.positive.le) (by linarith only [hs])
  have hrow : fee κ t.u.M₀ (C+1) ≤ t.u.M := by
    rw [← hc]
    exact t.u.row
  have hgap : 1+(2*(2*(C+1)+1))*(A₀+1) ≤ t.u.M := by
    rw [← hc,← ha]
    exact t.u.gap
  have hd : t.defect = surcharge κ (C+1) t.u.M₀ * (t.u.Z*t.η) := by
    rw [← hc]
    rfl
  rw [hd]
  exact step hr' he hn hl hx hz t.u.forward (t.small.trans hu) hC hw.small
    t.u.tuning.level hrow (hw.last.trans hgap) hw.step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
