module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Family

/-! Reflect the selected stationary probability itself. Analytic
identification uses the uncut source. Reflection uses a single localized
linear source with the same limiting law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Filter Reflection

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]
    {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)} {M : SpinTest 2 → ℝ}
    {X I : Type*} [MetricSpace X] {P : ∀ n, Cut (T n)} {R : ∀ n, Split (T n)}
    {u v : I → SpinTest 2} {A τ : ℝ}

/-- The observation index may contain every window on the open side.
The eventual support threshold can depend on the individual window. -/
theorem Reflection.Region.positive (D : Region X P R) (L : Tilt.Calibration T p M)
    {μ : FieldLaw 2} (hg : Generates (line M) μ)
    (hd : D.Decays p A τ) (hA : 0 ≤ A) (ht : 0 < τ)
    (hs : ∀ i, D.Local (u i))
    (he : ∀ i, ∀ᶠ n in atTop, ∀ j k x, (P n).piece j k ((R n).flip x) (u i) =
        (P n).piece ((R n).pair j) ((R n).pair k) x (v i)) :
    Positive μ u v :=
  positive_of_limit (fun n => (P n).split (R n))
    ((close_of_tail P L hA ht (D.tail hd hA ht)).tendsto L hg)
    (fun i => D.visible (hs i) (he i))

variable {B E H : Type*} [Fintype B] [MeasurableSpace B] [TopologicalSpace B]
    [DiscreteTopology B] [BorelSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] {b : ℕ} {K : Channel b B} {Z : Detector B E}
    {h : E → H} {U : E → Reader B} {G : E → Source} {q : E → Table B}

/-- A comparison at any one selected parameter may use a mirrored
calibration different from the one that originally selected the field.
Only agreement of the real source germs is used. -/
theorem Family.reflection (F : Family K Z h U G q) {z : E}
    (hz : ‖z‖ ≤ F.radius) (h0 : h z = 0)
    (D : Region X P R) (L : Tilt.Calibration T p M)
    (hg : ∀ f, G z f =ᶠ[nhds 0] line M f)
    (hd : D.Decays p A τ) (hA : 0 ≤ A) (ht : 0 < τ)
    (hs : ∀ i, D.Local (u i))
    (he : ∀ i, ∀ᶠ n in atTop, ∀ j k x, (P n).piece j k ((R n).flip x) (u i) =
        (P n).piece ((R n).pair j) ((R n).pair k) x (v i)) :
    Positive (F.field z) u v := by
  refine D.positive L ?_ hd hA ht hs he
  intro f
  filter_upwards [(F.realizes z hz h0).magnetic f, hg f] with t h' ht'
  exact ⟨h'.1, h'.2.trans ht'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
