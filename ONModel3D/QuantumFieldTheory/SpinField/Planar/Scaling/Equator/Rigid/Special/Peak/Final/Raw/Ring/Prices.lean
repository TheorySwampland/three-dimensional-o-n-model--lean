module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Trimmed
import Mathlib.Tactic.Positivity

/-! The spatial power is fixed before the requested order of screening.
The admissible room is then allowed to depend on that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Raw.Radial (Data)
open Peak (Sample)

variable {δ C₀ n : ℝ} {z : Sample}

theorem prices_at (h : Final.Moment.MixedAt s) :
    ∃ C ≥ (1:ℝ), ∀ m, PricesAt s m C := by
  obtain ⟨C₀,h₀,ε,hε,C,hC,k,h⟩ := h
  obtain ⟨D,hD,hd⟩ := Tile.directions k
  refine ⟨C,hC,?_⟩
  intro m
  obtain ⟨δ,hδ,O,ho,hf,h⟩ := h D hD m
  refine ⟨δ,hδ,C₀,h₀,ε,hε,O,ho,hf,?_⟩
  intro κ hκ r hr
  obtain ⟨K,hK,N,ξ,hξ,hh⟩ := h κ hκ r hr
  exact ⟨K,hK,N,ξ,hξ,fixed_estimate hh hd⟩

theorem prepared (h : Final.Moment.MixedAt s) (m : ℕ) : Prepared s m := by
  obtain ⟨C,hC,h⟩ := prices_at h
  exact (prepared_at (h m)).forget hC

theorem tight_at (h : Final.Moment.MixedAt s) : Tight s := by
  obtain ⟨C,hC,h⟩ := prices_at h
  obtain ⟨δ,hδ,C₀,h₀,ε,hε,O,ho,hf,h⟩ := h 0
  refine ⟨δ,hδ,C₀,h₀,O,ho,hf,?_⟩
  intro r hr H hh
  obtain ⟨K,hK,N,ξ,hξ,h⟩ := h 1 one_pos r hr
  obtain ⟨η,hη,M,hM⟩ := depth_large s hr.field.1 (log (exp 1*(1+H^3)))
  refine ⟨_,fixedCost_pos hh hC hK,max N M,min ξ η,lt_min hξ hη,?_⟩
  intro z hz hu hn hx F w P B e hs hb
  have he := hM z hz ((le_max_right ..).trans hn) (hx.trans (min_le_right ..))
  exact h z hz hu ((le_max_left ..).trans hn) (hx.trans (min_le_left ..)) e hs
    (hb.range (Tile.single e) hs he) _ (tight_cost hb (Tile.single e) hs hC hK hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
