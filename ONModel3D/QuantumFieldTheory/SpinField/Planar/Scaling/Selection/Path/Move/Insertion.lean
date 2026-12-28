module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase.Integral

/-! Identify the uncorrected response from the actual integral with signed period contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Meet Series Secant
open scoped Topology

variable {ι X V G U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {l : Filter ι} {w : ι → ℝ} {u : Family ι X X}
    {R : Family ι X (X →L[ℝ] G)} {p : Family ι X V}
    {M : Family ι X (G →L[ℝ] G)}

open MeasureTheory
open Chart.Phase (paid folded)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : V → G →L[ℝ] U} {C : V → G →L[ℝ] V} {B : V → G →L[ℝ] G}
    {a : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {c : FormalMultilinearSeries ℝ V (G →L[ℝ] V)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)} {o : V}
    {K : Family ι X (G →L[ℝ] U)}

structure Insertion (μ : Measure Ω) (o : V) (L : V →L[ℝ] U)
    (B : V → G →L[ℝ] G) (A : V → G →L[ℝ] U) (C : V → G →L[ℝ] V) where
  row : V → Ω → G →L[ℝ] V
  periods : V → Ω → ℤ
  balance : ∀ᶠ v in 𝓝 o,
    Integrable (fun i => L.comp (row v i)) μ ∧
    Integrable (fun i => paid (row v i) (B v) (periods v i)) μ ∧
    (∫ i, L.comp (row v i) ∂μ) = A v ∧
    (∫ i, paid (row v i) (B v) (periods v i) ∂μ) = C v

namespace Insertion

variable {L : V →L[ℝ] U} (s : Insertion μ o L B A C)

def full (v : V) : G →L[ℝ] U :=
  ∫ i, L.comp (folded (s.row v i) (B v) (s.periods v i)) ∂μ

variable [CompleteSpace V] [CompleteSpace U] [CompleteSpace G]

theorem raw (hA : HasFPowerSeriesAt A a o) (hC : HasFPowerSeriesAt C c o)
    (hB : HasFPowerSeriesAt B m o) (h₀ : B o = 0)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hw : PositiveScale l w) (hu : BoundedCoeff l u) (hR : BoundedCoeff l R)
    (hm : Modulo l w u (R ⋄ (identity ι X X + derivative u))
      ((identity ι X G + atTable m o p) ⋄ R))
    (hk : Evaluates l w p s.full K)
    (hr : Modulo l w u (derivative (read L p)) (K ⋄ R)) :
    Modulo l w u (derivative (read L p) + (fixed X L ⋄ atTable c o p ⋄ R) ⋄ derivative u)
      (atTable a o p ⋄ R) := by
  obtain ⟨⟨d,hd⟩,he⟩ := Chart.Phase.analytic L s.row s.periods hB.analyticAt h₀
    hA.analyticAt hC.analyticAt s.balance
  have ht := hk.close (Evaluates.field hd hp ho hw.zero) hp ho hw EventuallyEq.rfl
  exact drive L hA hd hC hB he hp ho hw hu hR hm (hr.trans ((ht.modulo u).before hR))

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
