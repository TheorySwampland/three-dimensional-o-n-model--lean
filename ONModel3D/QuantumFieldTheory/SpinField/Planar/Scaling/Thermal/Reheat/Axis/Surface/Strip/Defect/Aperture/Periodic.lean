module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Periodic

/-! Read a periodic digit insertion on the thermal interior board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality (reindex_trial trial)
open Equator.Loop.Time.Lower.Duality.Side (inside_factor outside_factor placed)
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (Compatible state_left)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024

open UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Equator.Loop.Time.Light.Slab.Angular (sectionAt matrixPeriod edgeNeighbourhood)

variable {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] [DecidableEq P]
    {d : Double X} {e : Double Y} {n b k : ℕ} {B C : ℕ+}
    {γ : ∀ j, d.Cut j ≃ e.Cut j} {s t : Finset Bit}

namespace Side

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
    Strip.Flat.layer β n b c (Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E u) (Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E v) * Strip.Plate.read β P (u.1 ∘ r) (v.1 ∘ r) =
      (Angular.matrixPeriod (Angular.sectionAt (Angular.sectionAt (0 : Flat.Section b c) a)) hfit M *
        Strip.Flat.layer β n b c) (Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E u) (Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E v) := by
  let P : Plate.Probe n := ⟨s, M, hfit, hM, false⟩
  let a₀ := Angular.sectionAt (0 : Flat.Section b c) a
  let q := Angular.sectionAt a₀
  let U := Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E u
  let V := Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E v
  have hread (w : d.SpinTable n × e.SpinTable n) (z : Sweep.Site) (hz : z ∈ P.region) :
      w.1 (r z) = Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E w (q z) := by
    change z ∈ Angular.edgeNeighbourhood (s.image Prod.fst) at hz
    rw [show q z = E (.inl (r z)) from (hr z hz).symm, state_left]
  have hp : Strip.Plate.read β P (u.1 ∘ r) (v.1 ∘ r) = Strip.Plate.read β P (U ∘ q) (V ∘ q) :=
    Strip.Plate.read_congr β P (hread u) (fun z hz => hread v z (P.sites_subset_region hz))
  have hratio := Strip.Angular.ratio_eq_kernel β a₀ hfit hq M (u := U) (v := V)
    (Plate.Probe.layers_zero (U ∘ q) (V ∘ q)) (Plate.Probe.layers_one (U ∘ q) (V ∘ q))
  have hm : Strip.Plate.read β P (U ∘ q) (V ∘ q) = Chess.ratio (Strip.Flat.layer β n b c) (Angular.matrixPeriod q hfit M) U V :=
    hratio.symm
  change Strip.Flat.layer β n b c U V * Strip.Plate.read β P (u.1 ∘ r) (v.1 ∘ r) =
    (Angular.matrixPeriod q hfit M * Strip.Flat.layer β n b c) U V
  rw [hp, hm]
  exact mul_div_cancel₀ _ (Strip.Cycle.layer_ne_zero β n b c U V)

set_option maxHeartbeats 2100000 in
/-- The cut estimate for actual finite digit matrices on a flat torus. -/
theorem placed_le (E : d.Site ⊕ e.Site ≃ Flat.Section B C)
    (h : Compatible d e (fun j z => z + Angular.sectionStep B C j) E γ)
    (q : P ≃ (Fin b → d.Ports n 1)) (q' : P ≃ (Fin b → e.Ports n 1))
    (he : ∀ z i, q' z i = (γ 1).arrowCongr (Equiv.refl (Angular.Bits n)) (q z i))
    (a : Sweep.Site) (hs : ∀ j ∈ s, j.2 < n) (ht : ∀ j ∈ t, j.2 < n)
    (hi : Set.InjOn (sectionAt (sectionAt (0 : Flat.Section B C) a))
      (↑(edgeNeighbourhood (s.image Prod.fst))))
    (ho : Set.InjOn (sectionAt (sectionAt (0 : Flat.Section B C) a)) (↑(t.image Prod.fst)))
    (r : Sweep.Site → d.Site)
    (hr : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst),
      E (.inl (r z)) = sectionAt (sectionAt (0 : Flat.Section B C) a) z)
    (hy : ∀ z ∈ t.image Prod.fst, ∀ x : d.Site,
      sectionAt (sectionAt (0 : Flat.Section B C) a) z ≠ E (.inl x))
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ)
    (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ)
    (hL : 100*m < L) (hl : k+b+k+1 = 2*L) (w : Matrix P P ℝ) (hw : w.PosDef) :
    let V := emptyPanel β e n b k q' w⁻¹
    let R : Plate.Probe n := ⟨s,M,hs,hM,false⟩
    ‖trial (Strip.Flat.layer β n B C) (placed a hs M) (placed a ht N) p m L‖^2 ≤
      ‖interior β d n b k q w (fun u v => Strip.Plate.read β R (u ∘ r) (v ∘ r)) p m L‖ * ‖V * Vᵀ‖ := by
  intro V R
  let φ := sectionAt (sectionAt (0 : Flat.Section B C) a)
  let A := matrixPeriod φ hs M
  let K := Strip.Flat.layer β n B C
  let B' := matrixPeriod φ ht N
  let T := reindexStarAlgEquiv ℂ ℂ (Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E).symm
  have hφ (z : Sweep.Site) (hz : z ∈ s.image Prod.fst) (y : e.Site) :
      φ z ≠ E (.inr y) := by
    rw [show φ z = E (.inl (r z)) from (hr z (Angular.subset_edgeNeighbourhood _ hz)).symm]
    exact fun he => Sum.inl_ne_inr (E.injective he)
  obtain ⟨A',_,hA⟩ := inside_factor E φ hs (hi.mono (Angular.subset_edgeNeighbourhood _)) hφ M
  obtain ⟨D,hD,hB⟩ := outside_factor E φ ht ho hy N
  change T A = A' ⊗ₖ (1 : Spins e n) at hA
  change T B' = (1 : Spins d n) ⊗ₖ D at hB
  have hc : Commute (T A) ((1 : Spins d n) ⊗ₖ D) := by
    rw [hA]
    simp only [Commute, SemiconjBy, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [reindex_trial (Planar.Recovery.Plane.Pressure.Thermal.Joint.state n E)]
  change ‖trial (T K) (T A) (T B') p m L‖ ^ 2 ≤ _
  rw [hB]
  refine trial_le β h q q' he (T A) D hc (hD.trans hN)
    (fun u v => Strip.Plate.read β R (u ∘ r) (v ∘ r)) ?_ p m L hL hl w hw
  intro u v
  change (T K) u v * Strip.Plate.read β R (u.1 ∘ r) (v.1 ∘ r) = (T A * T K) u v
  rw [← map_mul]
  exact marked_read β E a hs hi r hr M hM u v

end Side


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
