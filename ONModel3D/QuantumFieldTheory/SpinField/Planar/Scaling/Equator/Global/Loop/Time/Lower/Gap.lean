module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Strong
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Interior comparisons for bounded separated windows at every physical length unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index}

/-- Both probes use the same placement and refinement of the volume
and digit mesh. Their physical supports have a positive gap. -/
def Pairs (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (V : Filter Light.Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {A B : Set ℂ}, IsOpen A → Sweep.Window A → IsOpen B → Sweep.Window B →
    Disjoint (closure A) (closure B) →
      Light.Strong V ((test t ω A).joint (test t ω B)) Ω (M A) (M B)

theorem test_shift (t : ℕ → ℝ) (s : ℝ) (ω : ℕ → Circle × ℂ) (A : Set ℂ) :
    test (fun i => t i + s) ω A = test t ω (exp s • A) := by
  funext i n
  unfold test
  rw [exp_add]
  change sites (ω i) ((exp (t i) * exp s) • A) = sites (ω i) (exp (t i) • exp s • A)
  rw [mul_smul]

theorem window_shift (s : ℝ) {A : Set ℂ} (h : Sweep.Window A) :
    Sweep.Window (exp s • A) :=
  h.magnify (exp_pos s)

theorem closure_gap_shift (s : ℝ) {A B : Set ℂ} (h : Disjoint (closure A) (closure B)) :
    Disjoint (closure (exp s • A)) (closure (exp s • B)) := by
  have hs := (exp_pos s).ne'
  rw [closure_smul₀' hs,closure_smul₀' hs,← preimage_smul_inv₀ hs,← preimage_smul_inv₀ hs]
  exact h.preimage _

theorem Pairs.shift (h : Pairs Ω (planeNet N) t V) (s : ℝ) :
    Pairs Ω (planeNet (Scale.units N s)) (fun i => t i + s) V := by
  intro ω hω A B ha ha' hb hb' hd
  rw [test_shift,test_shift,Scale.plane_smul,Scale.plane_smul]
  exact h ω hω (ha.smul₀ (exp_pos s).ne') (window_shift s ha')
    (hb.smul₀ (exp_pos s).ne') (window_shift s hb') (closure_gap_shift s hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
