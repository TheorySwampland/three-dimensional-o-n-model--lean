module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble.Definition

/-! A marked reading in one board gives the corresponding periodic matrix insertion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open UniqueCFT.Entropy
open Light.Slab
open Recovery.Plane.Balance.Heat.Board (Double)
open Recovery.Plane.Pressure.Thermal
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Matrix.Norms.L2Operator

theorem marked_read {X Y : Type} {d : Double X} {e : Double Y} {n : ℕ} {b c : ℕ+} {s : Finset Bit}
    (E : d.Site ⊕ e.Site ≃ Flat.Section b c) (a : Sweep.Site)
    (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (Angular.sectionAt (Angular.sectionAt (0 : Flat.Section b c) a))
      (↑(Angular.edgeNeighbourhood (s.image Prod.fst))))
    (r : Sweep.Site → d.Site)
    (hr : ∀ z ∈ Angular.edgeNeighbourhood (s.image Prod.fst),
      E (.inl (r z)) = Angular.sectionAt (Angular.sectionAt (0 : Flat.Section b c) a) z)
    (M : Matrix (Row s) (Row s) ℂ) (hM : ‖M‖ ≤ 1) (u v : d.SpinTable n × e.SpinTable n) :
    let P : Plate.Probe n := ⟨s, M, hfit, hM, false⟩
    Flat.layer n b c (Joint.state n E u) (Joint.state n E v) * P.read (u.1 ∘ r) (v.1 ∘ r) =
      (Angular.matrixPeriod (Angular.sectionAt (Angular.sectionAt (0 : Flat.Section b c) a)) hfit M *
        Flat.layer n b c) (Joint.state n E u) (Joint.state n E v) := by
  let P : Plate.Probe n := ⟨s, M, hfit, hM, false⟩
  let a₀ := Angular.sectionAt (0 : Flat.Section b c) a
  let q := Angular.sectionAt a₀
  let U := Joint.state n E u
  let V := Joint.state n E v
  have hread (w : d.SpinTable n × e.SpinTable n) (z : Sweep.Site) (hz : z ∈ P.region) :
      w.1 (r z) = Joint.state n E w (q z) := by
    change z ∈ Angular.edgeNeighbourhood (s.image Prod.fst) at hz
    rw [show q z = E (.inl (r z)) from (hr z hz).symm, Joint.state_left]
  have hp : P.read (u.1 ∘ r) (v.1 ∘ r) = P.read (U ∘ q) (V ∘ q) :=
    P.read_congr (hread u) (fun z hz => hread v z (P.sites_subset_region hz))
  have hratio := Angular.ratio_eq_kernel a₀ hfit hq M (u := U) (v := V)
    (Plate.Probe.layers_zero (U ∘ q) (V ∘ q)) (Plate.Probe.layers_one (U ∘ q) (V ∘ q))
  have hm : P.read (U ∘ q) (V ∘ q) = Chess.ratio (Flat.layer n b c) (Angular.matrixPeriod q hfit M) U V :=
    hratio.symm
  change Flat.layer n b c U V * P.read (u.1 ∘ r) (v.1 ∘ r) =
    (Angular.matrixPeriod q hfit M * Flat.layer n b c) U V
  rw [hp, hm]
  exact mul_div_cancel₀ _ (Angular.layer_entry_ne_zero U V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
