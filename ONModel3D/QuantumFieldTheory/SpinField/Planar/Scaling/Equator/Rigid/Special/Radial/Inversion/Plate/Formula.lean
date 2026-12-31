module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Prepared

/-! The quadratic plate integral is a translation plate in the
inverted picture. Its generator is therefore the opposite energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open WallFilter.Plane (Annular Region opposite)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H}
    {G : Ground H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {v w : H} {r b d e q : ℝ}
    {g : Germ R p (Fin 3)}

local notation "U₀" => time R
local notation "Ω₀" => G.vacuum
local notation "σ₀" => V.conjStarAlgEquiv


namespace Plate.Identity

theorem formula (h : Identity (l := l) G V g) (hr : 0 < r) (hb : 0 < b)
    (hq : r ≤ q) (ha : Annular G U₀ V l r b A)
    (hd : 0 < d) (he : 0 < e) (hs : d ≤ 1/(256*b)) (hc : Annular G U₀ V l d e B) :
    (∫ y, (plateAt q y * ‖y‖^2) • Trace.jump g (B Ω₀) A Ω₀ 0 y) =
      ⟪B Ω₀,energy (opposite U₀ V) (A Ω₀)⟫_ℂ := by
  have hz := smooth_orbit (hc.direct h.region) h.fixed
  have hw := smooth_orbit (hc.inverse h.region) h.fixed
  have hv : V (A Ω₀) ∈ orbit U₀ := by
    rw [vector h.region]
    exact smooth_orbit (ha.inverse h.region) h.fixed
  have hi := kelvin_plate hr hb hq (h.exterior hr (ha.direct h.region) hz h.fixed)
    (h.exterior hb (ha.inverse h.region) hw h.fixed)
    (fun _ hy => h.compare hr hb ha hd he hs hc hy)
  rw [hi,h.time_plate hb (ha.inverse h.region) hw,
    WallFilter.Plane.Tempered.reverse_energy _ hv,
    ← vector h.region,← vector h.region,← (V).inner_map_map (B Ω₀) (V _),
    h.region.toRelations.twice]

end Plate.Identity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
