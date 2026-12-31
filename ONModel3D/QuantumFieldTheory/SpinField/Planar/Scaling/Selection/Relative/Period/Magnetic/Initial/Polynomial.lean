module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Pure compact polynomial tests as normal measures. A single
coordinate of a trigonometric reader can be substituted wherever
these polynomial tests pair with the prescribed exterior factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical Metric
open Slot (Mass Local)
open Packing (Points cube)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}

/-- Each local factor has a single real test for each magnetic color. -/
structure Polynomial (q : ℝ) where
  n : ℕ
  color : Fin n → Fin 2
  test : Fin 2 → RealTest
  support : ∀ j, tsupport ⇑(test j) ⊆ closedBall 0 q

namespace Polynomial

variable (p : Polynomial q) (g : Layout F u q) (h : Admissible F η d)

def spin (i : Fin p.n) : SpinTest 2 := componentTest (N := 2) (p.color i) (p.test (p.color i))

def value (ω : Field 2) := ∏ i, ω (p.spin i)

theorem square (hm : FirstZero.RegularLaw μ) : MemLp p.value 2 μ.toMeasure :=
  memLp_product hm.products p.spin

def weight (η : Wide) (d : ℝ) :=
  g.reading η (fun j => ⇑(p.test j)) d (Layout.unity F u) p.color

include h in
theorem integrable : Integrable (p.weight g η d) (Measure.pi fun _ => cube) :=
  g.integrable_reading η h (fun j => (p.test j).continuous) _ p.color

def mass (h : Admissible F η d) : Mass F u :=
  N.weighted (p.integrable g h) (g.diagram p.color) (g.measurable_diagram p.color)

theorem eval (L : Table.Map (Local F u)) :
    N.eval _ (p.mass g h) L =
      ∫ x, g.reading η (fun j => ⇑(p.test j)) d L p.color x ∂Measure.pi (fun _ => cube) := by
  rw [mass,N.eval_weighted]
  exact integral_congr_ae (.of_forall fun x => (g.reading_eq η _ _ L p.color x).symm)

end Polynomial

theorem coordinate (hw : Admissible F η d) {Y : A → Mass F u} {T : Reader A}
    (hr : Represents g η d Y T) (hm : FirstZero.RegularLaw μ) (a : A)
    {f : Mass F u → ℝ} (hf : Tested f) {Z : Field 2 → ℝ} (hZ : MemLp Z 2 μ.toMeasure)
    (hp : ∀ p : Polynomial q,
      f (p.mass g hw) = ∫ ω, p.value ω * Z ω ∂μ.toMeasure) :
    f (Y a) = ∫ ω, (T.law ω).mass a * Z ω ∂μ.toMeasure := by
  obtain ⟨L,hL⟩ := hf
  rw [hL]
  refine hr.pair μ L Z (Exterior.of_pair hm hZ ?_) a
  intro k c b hb
  let p : Polynomial q := ⟨k,c,b,hb⟩
  exact (p.eval g hw L).symm.trans ((hL _).symm.trans (hp p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
