module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Coordinate

/-! Read the actual scalar part as a continuous linear map on the
activity space. Its rooted norm gives the smallness for extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {X : Type} [Fintype X] {c : Canvas X}
    {G : Finset X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : Finset X → ℕ} {A B D R : ℝ} {H : Gas X} {N : X → Finset X}
    {a : ∀ s, G s →L[ℂ] ℂ}

def scalar (c : Canvas X) (a : ∀ s, G s →L[ℂ] ℂ) (z : ↥(c.space ℂ G)) (s : Finset X) :=
  a s (c.atSet ℂ G s z)

theorem scalar_analytic (c : Canvas X) (a : ∀ s, G s →L[ℂ] ℂ)
    (s : Finset X) (z : ↥(c.space ℂ G)) :
    AnalyticAt ℂ (fun y => scalar c a y s) z :=
  ((a s).comp (c.atSet ℂ G s)).analyticAt _

theorem small (hD : 0 ≤ D) (hB : D * (5*R) ≤ B)
    (h : ∀ s ∈ c.live, ‖a s‖ * exp (3 * (d s : ℝ)) ≤ D)
    (hd : ∀ s ∈ c.live, s.card ≤ d s)
    (hn : ∀ x y, H.clash x y → y ∈ N x)
    (hb : ∀ x, (N x).card * (2*B) ≤ 1)
    (z : ↥(c.space ℂ G)) (hz : ‖z‖ ≤ 5*R) :
    Local (blocks H) c.live id N d B (scalar c a z) :=
  ⟨touching c hn,hd,hb,fun x => (root a hD h z x).trans
    ((mul_le_mul_of_nonneg_left hz hD).trans hB)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
