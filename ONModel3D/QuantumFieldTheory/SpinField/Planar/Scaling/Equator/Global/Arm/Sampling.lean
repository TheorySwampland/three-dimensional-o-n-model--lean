module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box

/-! Use one magnetic realization for all fixed rectangles and
all separated two-window measurements. The tube readings require
neither a selected law nor a limit at zero opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Critical NonGaussian
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {F : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d : ℝ} {Q : FieldLaw 2 → ℝ → ℝ → ℝ → ℝ → Prop}
    {Z : FieldLaw 2 → ℝ → ℝ} {ρ : FieldLaw 2 → ℝ}

theorem separated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : ∀ v w l e, 0 ≤ v → 0 ≤ w → 0 < e → e < l →
      ∀ P ∈ clusterLaws ν S p, ∃ M : ℝ, ∀ a : ℕ → Spacing, Vanishing a →
      HasFieldLimit atTop (fun j => Scaling.law ν S (probeUnit ν S p) (a j)) P →
      Tendsto (fun j => mutualCost F (Slot.A (a j).val⁻¹ v l e) (Slot.B (a j).val⁻¹ w l e))
        atTop (𝓝 M)) :
    Exterior (probe ν S p) (clusterLaws ν S p) F := by
  classical
  intro v w l e hv hw he hl
  choose! M hm using h v w l e hv hw he hl
  refine ⟨M,fun P hP t ht hy => ?_⟩
  have ha : Vanishing (Selection.Speed.spacing ∘ t) := tendsto_exp_neg_atTop_nhds_zero.comp ht
  have H := hm P hP _ ha (Selection.probe_limit_of_tendsto hν hS hp ha hy)
  simpa only [Function.comp_def,Selection.Speed.spacing,exp_neg,inv_inv] using H

theorem table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Box F Λ R) (ht : TranslationInvariant F) (hC : 0 ≤ C)
    (ha : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d) (hb : Buffer.Tips F) (hc : Buffer.Slit F)
    (he : Exterior (probe ν S p) (clusterLaws ν S p) F) :
    ∃ f, Table ν S p F f := by
  have hu := (Buffer.coarse h.submod h.exterior hb hc).sublinear (h.entropy ht) h ha hC
  have hj := he.joint (probe_trajectory hν hS hp) (Buffer.fine h.submod h.exterior hb hc)
  exact finite_arms hν hS hp (h.entropy ht) hu hj

def Rectangle (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (F : Finset Sweep.Site → ℝ) (Q : FieldLaw 2 → ℝ → ℝ → ℝ → ℝ → Prop)
    (Z : FieldLaw 2 → ℝ → ℝ) : Prop :=
  ∀ P ∈ clusterLaws ν S p, ∀ a : ℕ → Spacing, Vanishing a →
    HasFieldLimit atTop (fun j => Scaling.law ν S (probeUnit ν S p) (a j)) P →
    Tube.Lower F (Q P) (fun j => (a j).val⁻¹) ∧ Tube.Upper F (Z P) (fun j => (a j).val⁻¹)

theorem strip (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Box F Λ R) (ht : TranslationInvariant F) (hC : 0 ≤ C)
    (hd : 0 < d) (ha : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d)
    (hq : ∀ P ∈ clusterLaws ν S p, Tube.Magnetic (Q P) (Z P) (ρ P))
    (hr : Rectangle ν S p F Q Z) :
    StripReading (probe ν S p) (clusterLaws ν S p) (Tube.reading F) (fun P => Z P 2) := by
  apply Tube.strip_reading (h.entropy ht) (h.buffered hC hd ha) (h.separated hd ha)
    (h.partition ht hC ha) h.exterior hC hq
  intro P hP t hu hy
  have hv : Vanishing (Selection.Speed.spacing ∘ t) := tendsto_exp_neg_atTop_nhds_zero.comp hu
  have H := hr P hP _ hv (Selection.probe_limit_of_tendsto hν hS hp hv hy)
  simpa only [Function.comp_def,Selection.Speed.spacing,exp_neg,inv_inv] using H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
