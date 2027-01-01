module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Series

/-! Construct one family of microscopic sensors, remembering the chart formula used for every remote word. -/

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

variable {Δ : ℝ}

def Charts (μ : FieldLaw 2) (U : Reader A) (s : Resolution) (m N : ℕ) (Z : Finset Site)
    (d : Spacing) (z : Point 2) (i : Site → Fin (s.count m)) (P : Sensor (Field 2) A) :=
  ∃ v : Outer μ U m N Z, P = install v ∧
    ∀ y, ∀ hy : y ∈ Z, ∀ he : y ∉ box N, At s m (i y) d z Δ (v y hy he)

theorem atlas (hc : Stress.ConformalLaw μ Δ) (hu : Tight U)
    {Z : ℕ → Finset Site} {N : ℕ → ℕ} {D : ℕ → Spacing} {I : ∀ m, Site → Fin (s.count m)}
    (h₀ : 0 < c) (hε : 0 < ε)
    (hd : ∀ᶠ m in atTop, c * s.width m ≤ (D m).val)
    (hi : ∀ᶠ m in atTop, ∀ y ∈ Z m, y ∉ box (N m) → ε ≤ dist (s.center m (I m y)) (embed z)) :
    ∃ P : ℕ → Sensor (Field 2) A,
      ∀ᶠ m in atTop, Charts (Δ := Δ) μ U s m (N m) (Z m) (D m) z (I m) (P m) := by
  have he : ∀ᶠ m in atTop, ∃ P, Charts (Δ := Δ) μ U s m (N m) (Z m) (D m) z (I m) P := by
    filter_upwards [clear_eventually s h₀ hε,hd,hi] with m hm hd' hi'
    have ht (y : Site) (hy : y ∈ Z m) (hx : y ∉ box (N m)) :=
      (hm (D m) hd' (I m y) z (hi' y hy hx)).cell hc hu
    choose v hv using ht
    exact ⟨install v,v,rfl,hv⟩
  let P (m : ℕ) := if h : ∃ P, Charts (Δ := Δ) μ U s m (N m) (Z m) (D m) z (I m) P then
    h.choose else U.sensor
  refine ⟨P,he.mono fun m hm => ?_⟩
  simp only [P,dite_eq_left hm]
  exact hm.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
