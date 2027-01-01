module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Lenses

/-! An injective placement beyond the central lattice tiles realizes all the experimental separation conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

variable {Δ : ℝ} {j : Fin (s.count m)}
    {v w : Cell μ U (Recovery.Smooth.Exterior.outside (margin m))}
    {q n : ℕ} {L : Finset Index} {y y' : Site} {a : Spacing}

theorem placed {t : Outer μ U m N Z} {a : Site → Fin (s.count m)}
    (ht : ∀ y, ∀ hy : y ∈ Z, ∀ ho : y ∉ box N, At s m (a y) d z Δ (t y hy ho))
    (hb : ∀ y ∈ Z, y ∉ box N → Beyond s m N (a y) d z)
    (hi : Set.InjOn a (↑(Z \ box N) : Set Site)) (q k l r : ℕ) (J : Finset Index) :
    Experiment.Pixels.Placed q k l r (fun y hy ho => (t y hy ho).image) J where
  compact y hy ho := (ht y hy ho).1
  reflects y hy ho := (ht y hy ho).reflects
  distinct _ _ hy hz uy uz hn := (ht _ hy uy).distinct (ht _ hz uz)
    (fun he => hn (hi (Finset.mem_sdiff.mpr ⟨hy,uy⟩) (Finset.mem_sdiff.mpr ⟨hz,uz⟩) he))
  remote _ hy uy _ he := (hb _ hy uy).remote (ht _ hy uy) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
