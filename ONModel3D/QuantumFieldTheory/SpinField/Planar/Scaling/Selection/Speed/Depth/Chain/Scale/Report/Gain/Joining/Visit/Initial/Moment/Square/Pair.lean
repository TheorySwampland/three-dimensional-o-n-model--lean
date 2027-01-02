module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Transport

/-! Apply the moving certificate on the weighted image law. The other
coordinates may have all moments while the last density needs only two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square

open MeasureTheory Network Network.Flow Finset Critical
open Flow.Slot (Local Mass)
open Reference (Reader)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {Y : A → Mass F u} {T : Reader A} {H Z : Field 2 → ℝ}
    {v : Field 2 → Field 2} {L : Table.Map (Local F u)}

open Metric
open Packing (cube)
open Stress.Shear.Net.Law (memLp_product)

def PolynomialPair (g : Layout F u q) (η : Wide) (d : ℝ) (μ : FieldLaw 2)
    (v : Field 2 → Field 2) (H Z : Field 2 → ℝ) (L : Table.Map (Local F u)) : Prop :=
  ∀ (k : ℕ) (c : Fin k → Fin 2) (f : Fin 2 → RealTest),
    (∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) →
      (∫ x, g.reading η (fun j => ⇑(f j)) d L c x ∂Measure.pi (fun _ => cube)) =
        ∫ ω, (∏ i, v ω (componentTest (c i) (f (c i)))) * (H ω * Z ω) ∂μ.toMeasure

def ReaderPair (g : Layout F u q) (η : Wide) (d : ℝ) (μ : FieldLaw 2)
    (Y : A → Mass F u) (T : Reader A) : Prop :=
  ∀ v, MeasurePreserving v μ.toMeasure μ.toMeasure →
    ∀ H Z, Moments μ H → MemLp Z 2 μ.toMeasure →
    ∀ L, PolynomialPair g η d μ v H Z L → ∀ a,
      N.eval _ (Y a) L = ∫ ω, (T.law (v ω)).mass a * (H ω * Z ω) ∂μ.toMeasure

theorem certified (hr : Certified g η d Y T) (hm : Bounded q μ) :
    ReaderPair g η d μ Y T := by
  intro v hv H Z hH hZ L hp a
  obtain ⟨ν,hν,W,hW,he⟩ := transport hm hv hH hZ
  refine (hr.pair ν L W ⟨hν,hW,?_⟩ a).trans (he _ (reader_square ν T a))
  intro k c f hf
  exact (hp k c f hf).trans (he _ (memLp_product hν.products
    (fun i => componentTest (N := 2) (c i) (f (c i))))).symm

theorem ReaderPair.coordinate (hw : Admissible F η d) (hr : ReaderPair g η d μ Y T)
    (a : A) (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    {f : Mass F u → ℝ} (hf : Tested f) (hH : Moments μ H) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : ∀ p : Polynomial q,
      f (p.mass g hw) = ∫ ω, p.value (v ω) * (H ω * Z ω) ∂μ.toMeasure) :
    f (Y a) = ∫ ω, (T.law (v ω)).mass a * (H ω * Z ω) ∂μ.toMeasure := by
  obtain ⟨L,hL⟩ := hf
  refine (hL _).trans (hr v hv H Z hH hZ L ?_ a)
  intro n c b hb
  let p : Polynomial q := ⟨n,c,b,hb⟩
  exact (p.eval g hw L).symm.trans ((hL _).symm.trans (hp p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square
end
