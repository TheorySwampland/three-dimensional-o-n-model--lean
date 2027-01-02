module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Law

/-! Transfer one moving-law coordinate by the adjoint of a measure-preserving view. Polynomial test moments require only the supplied products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Critical
open Flow.Slot (Local Mass)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product memLp_power)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {Y : A → Mass F u} {T : Reader A} {Z : Field 2 → ℝ}

theorem moment_of_poly (hm : Bounded q μ) (p : Polynomial q) :
    Moments μ p.value :=
  Moments.prod univ (X := fun i ω => ω (p.spin i)) (fun _ => memLp_power hm.products _)

theorem coordinate_view {v : Field 2 → Field 2} (hw : Admissible F η d)
    (hr : Realized g η d Y T μ) (hm : Bounded q μ) (a : A)
    (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    {f : Mass F u → ℝ} (hf : Tested f) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : ∀ p : Polynomial q,
      f (p.mass g hw) = ∫ ω, p.value (v ω) * Z ω ∂μ.toMeasure) :
    f (Y a) = ∫ ω, (T.law (v ω)).mass a * Z ω ∂μ.toMeasure := by
  obtain ⟨W,hW,he⟩ := transport hv hZ
  obtain ⟨L,hL⟩ := hf
  refine (hL _).trans ((hr.pair L W ⟨hm,hW,?_⟩ a).trans (he _ (reader_square μ T a)))
  intro n c b hb
  let p : Polynomial q := ⟨n,c,b,hb⟩
  refine (p.eval g hw L).symm.trans ((hL _).symm.trans ((hp p).trans ?_))
  exact (he _ (memLp_product hm.products p.spin)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
