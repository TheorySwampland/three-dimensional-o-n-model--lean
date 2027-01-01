module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Cover

/-! Integrate the insertion over a physical shell in any jet test.
The scalar density on the marked sphere includes its volume factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J P : Type} [CommRing J] [Algebra ℝ J] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    (m : ℕ) (σ : P → Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (A : P → ℝ) (hA : Measurable A) (ha : ∀ p, 0 < A p) (c : Weight P)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (p : P) (hf : ∀ i : Fin r, Fair volume (F.grain m σ Z)
      (fun q => A q.1) F.bound (p,i))

local notation "Y₀" => Set.preimage (Prod.mk p) Z
local notation "R₀" => Separated.Quotient D M

include hx h₀ hf in
theorem shell_read (i : Fin r) (φ : Dual ℝ (R₀)) :
    let g := (Y₀).indicator fun y => ((F.around m (σ p) y).2.val^3)⁻¹
    Integrable (fun y => g y * φ (read o u x D M (covered E m σ hσ c) ((p,i),y))) ∧
    φ (read o u x D M (F.denseAt E he m σ hσ Z hZ A hA ha c) (p,i)) =
      ∫ y, g y * φ (read o u x D M (covered E m σ hσ c) ((p,i),y)) := by
  intro g
  have hg : g = fun y => F.grain m σ Z ((p,i),y) := by
    funext y
    by_cases hy : (p,y) ∈ Z
    · simp only [g,Frame.grain,Set.indicator_of_mem hy,
        Set.indicator_of_mem (show y ∈ Y₀ from hy)]
    simp only [g,Frame.grain,Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (show y ∉ Y₀ from hy)]
  rw [hg]
  exact average_read D M (covered E m σ hσ c) (c := c.pull Prod.fst measurable_fst)
    rfl (F.measurable_grain m hσ hZ) (hA.comp measurable_fst)
    (fun q => ha q.1) F.bound_nonneg hx h₀ (hf i) φ

include hx h₀ hf in
set_option maxHeartbeats 1400000 in
theorem shell {H : Point 2 → J}
    (h : ∀ y ∈ Y₀, atPlace u x D M π T E (σ p,F.around m (σ p) y) = H y)
    (hc : ∀ y ∈ Y₀, ChargedAt F m σ c p y ∨ H y = 0) (μ : Dual ℝ J) :
    IntegrableOn (fun y => ((F.around m (σ p) y).2.val^3)⁻¹ * μ (H y)) (Y₀) ∧
    μ (row (R := R₀) π T
        (fun i => read o u x D M (F.denseAt E he m σ hσ Z hZ A hA ha c) (p,i))) =
      ∫ y in Y₀, ((F.around m (σ p) y).2.val^3)⁻¹ * μ (H y) := by
  let w y i := read o u x D M (covered E m σ hσ c) ((p,i),y)
  let v i := read o u x D M (F.denseAt E he m σ hσ Z hZ A hA ha c) (p,i)
  have hm : MeasurableSet (Y₀) := measurable_prodMk_left hZ
  have heq (y) (hy : y ∈ Y₀) : row (R := R₀) π T (w y) = H y := by
    refine (cover_read D M π T E he m σ hσ c p y ?_).trans (h y hy)
    rw [h y hy]
    exact hc y hy
  have hr := row_region (R := R₀) (J := J) (I := Fin r) (ν := volume)
    (g := fun y => ((F.around m (σ p) y).2.val^3)⁻¹) (p := w) (v := v)
    π T hm heq (shell_read D M E he m σ hσ Z hZ A hA ha c hx h₀ p hf) μ
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
