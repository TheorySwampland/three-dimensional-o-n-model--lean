module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Periodic
public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Density
public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar

/-! The finite Gaussian model at unequal half times is a product of a zero mode and independent two-layer bridges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Mehler (Label)
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ} {S : Finset Label}

open FixedCenter.Four
open Truncation (Space)
open scoped ENNReal

/-- The normalized bridge measure in a real Fourier pair. -/
def oscillators (N : ℕ+) (S : Finset Label) (r R : ℕ) : Measure (Ratio.Block N S) :=
  Measure.pi fun k : ↥S => Mehler.law (Mehler.Index N)
    (Mehler.half r k.val.val) (Mehler.half R k.val.val)

/-- The two-layer law of the finitely many retained modes. -/
def model (N : ℕ+) (S : Finset Label) (ρ : ℝ) (r R : ℕ) : Measure (Space N S) :=
  (Noise.gaussian 0 (ZeroMode.joint ρ r R).toNNReal).prod (oscillators N S r R)

def radial (ρ : ℝ) (r R : ℕ) (v : Rotor.Field N) :=
  Mehler.pdf (ZeroMode.joint ρ r R) 0 v

def block (r R : ℕ) (v : Ratio.Block N S) : ℝ :=
  ∏ k : ↥S, Mehler.joint (Mehler.half r k.val.val) (Mehler.half R k.val.val) (v k)

def density (ρ : ℝ) (r R : ℕ) (z : Space N S) : ℝ :=
  radial ρ r R z.1 * block r R z.2

theorem oscillators_probability (N : ℕ+) (S : Finset Label) (hr : 0 < r) (hR : 0 < R) :
    IsProbabilityMeasure (oscillators N S r R) := by
  have : ∀ k : ↥S, IsProbabilityMeasure (Mehler.law (Mehler.Index N)
      (Mehler.half r k.val.val) (Mehler.half R k.val.val)) :=
    fun k => Mehler.law_probability _ (Mehler.half_mem hr _) (Mehler.half_mem hR _)
  unfold oscillators
  infer_instance

theorem model_probability (N : ℕ+) (S : Finset Label) (ρ : ℝ) (hr : 0 < r) (hR : 0 < R) :
    IsProbabilityMeasure (model N S ρ r R) := by
  have := oscillators_probability N S hr hR
  unfold model
  infer_instance

theorem radial_pos (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (z : Rotor.Field N) :
    0 < radial ρ r R z :=
  Mehler.pdf_pos (ZeroMode.joint_pos hρ hr hR) _ _

theorem block_pos (hr : 0 < r) (hR : 0 < R) (v : Ratio.Block N S) : 0 < block r R v :=
  Finset.prod_pos fun _ _ =>
    Mehler.joint_pos (Mehler.half_mem hr _) (Mehler.half_mem hR _) _

theorem continuous_radial (N : ℕ+) (ρ : ℝ) (r R : ℕ) :
    Continuous (radial (N := N) ρ r R) :=
  by
    have hh : Continuous (fun z : Rotor.Field N => ((0 : Rotor.Field N), z)) :=
      continuous_const.prodMk continuous_id
    have hc := (Mehler.continuous_pdf (ZeroMode.joint ρ r R)).comp hh
    rw [Function.comp_def] at hc
    exact hc

theorem continuous_block (N : ℕ+) (S : Finset Label) (r R : ℕ) :
    Continuous (block (N := N) (S := S) r R) :=
  continuous_finsetProd _ fun k _ => (Mehler.continuous_joint _ _).comp (continuous_apply k)

theorem continuous_density (N : ℕ+) (S : Finset Label) (ρ : ℝ) (r R : ℕ) :
    Continuous (density (N := N) (S := S) ρ r R) :=
  ((continuous_radial N ρ r R).comp continuous_fst).mul
    ((continuous_block N S r R).comp continuous_snd)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end
