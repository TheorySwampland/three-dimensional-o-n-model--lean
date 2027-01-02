module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Price
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds for a full posterior covariance that retain linear dependence on both inserted functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate

open Finset Reference
open PowerSeries (coeff constantCoeff)
open WordJet (Direction)
open Actual Actual.Ancestor
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Power (Pair)
open Potential.Posterior (Envelope tableAt channel background from_jet)
open Backward (kernel covariance)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Marginal.Correction (reciprocal)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N n s k r : ℕ} {K : Channel (width m) A}
    {p q : Letters A} {C D E : ℝ}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (y : ℕ → Pair A s)

variable {f g : Word A n → Direction}

theorem diff (hr : 0 < r) (hf : Potential.Posterior.Envelope p k r D f) (hg : Potential.Posterior.Envelope p k r E g) :
    Potential.Posterior.Envelope p k r (D+E) (f-g) := by
  intro j hj
  simp only [Pi.sub_apply,map_sub]
  exact (Reverse.normAt_sub p hr (fun x => coeff j (f x)) (fun x => coeff j (g x))).trans
    (add_le_add (hf j hj) (hg j hj))

theorem plus (hr : 0 < r) (hf : Potential.Posterior.Envelope p k r D f) (hg : Potential.Posterior.Envelope p k r E g) :
    Potential.Posterior.Envelope p k r (D+E) (f+g) := by
  intro j hj
  simp only [Pi.add_apply,map_add]
  exact (Potential.Posterior.Paid.norm_add p hr
    (fun x => coeff j (f x)) (fun x => coeff j (g x))).trans
    (add_le_add (hf j hj) (hg j hj))

def factor (k : ℕ) := ((k:ℝ)+1)^2

include hp in
theorem product (hr : 0 < r) (hf : Potential.Posterior.Envelope p k (2*r) D f) (hg : Potential.Posterior.Envelope p k (2*r) E g) :
    Potential.Posterior.Envelope p k r (factor k*D*E) (f*g) := by
  have he : factor k*D*E = (((k:ℝ)+1)*D)*(((k:ℝ)+1)*E) := by unfold factor; ring
  rw [he]
  exact from_jet hp hr ((hf.jet hp (by positivity)).product (hg.jet hp (by positivity)))

abbrev Limit (p q : Letters A) (k r : ℕ) (D : ℝ)
    (R : (Word A (combine N m) → Direction) → Word A N → Direction) :=
  ∀ {f : Word A (combine N m) → Direction} {E : ℝ}, Potential.Posterior.Envelope p k (2*(2*r)) E f →
    Potential.Posterior.Envelope q k r (D*E) (R f)

def charge (k : ℕ) (C : ℝ) := C*factor k + factor k*C*C

include hq in
theorem marked {v f : Word A (combine N m) → Direction}
    (hr : 0 < r) (h : Limit p q k (2*r) C (kernel hc hp y N))
    (hv : Potential.Posterior.Envelope p k (2*(2*(2*(2*r)))) D v)
    (hf : Potential.Posterior.Envelope p k (2*(2*(2*(2*r)))) E f) :
    Potential.Posterior.Envelope q k r (charge k C*D*E) (covariance hc hp y N v f) := by
  have he : charge k C*D*E = C*(factor k*D*E)+factor k*(C*E)*(C*D) := by unfold charge; ring
  rw [he]
  exact diff hr ((h (product hp (by omega) hv hf)).mono le_rfl (by omega) le_rfl)
    (product hq hr (h (hf.mono le_rfl (by omega) le_rfl))
      (h (hv.mono le_rfl (by omega) le_rfl)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate
end
