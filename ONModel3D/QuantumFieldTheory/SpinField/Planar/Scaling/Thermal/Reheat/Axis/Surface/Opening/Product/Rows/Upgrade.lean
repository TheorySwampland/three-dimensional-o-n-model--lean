module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Upgrade
import Mathlib.Tactic.Linarith

/-! Reduce a local operator to a finite insertion at an arbitrary later
depth. Its errors are controlled uniformly at the sampled vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator
open Equator.Contact.Outer.Entry (Head)
open Recover
open scoped Topology

variable {V : Ultrafilter Index} {U : Ultrafilter ℕ} {A P Q : Sites}

variable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E] {ρ : Measure Ξ}
    {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → E}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {M B : VonNeumannAlgebra H}

set_option maxHeartbeats 1000000 in
theorem of_prepared (hU : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter Index) ≤ mesh U)
    (hΩ : S Ω = Ultra.vector V (Surface.state β))
    (hcyc : Dense {y : H | ∃ R : H →L[ℂ] H, R ∈ B ∧ y = R Ω})
    (hc : ∀ Z ∈ region V (patch P) (patch_fit hV P), pullback S Z ∈ B.commutant)
    (hy : ∀ Z ∈ region V (patch P) (patch_fit hV P), Commute Z Y)
    (hq : ∀ i, Q i ⊆ A i) (ha : ∀ i, A i ⊆ P i)
    (hprep : ∀ η : ℝ, 0 < η → η ≤ 1 → Prepared ρ β π g ha η)
    (hRef : ∀ᶠ k in depth, Local S M Y ((referenceTable β ha k).read V))
    (hMask : ∀ {I : Type} [Fintype I] [DecidableEq I] {L : E → I},
      (∀ j, MeasurableSet (L ⁻¹' {j})) → ∀ᶠ k in depth,
      ∀ a : ∀ i, Head (A i) (P i) (k i) → I, Strong (A := A) (P := P) (k := k) ρ π g L a →
        ∀ j, Reduces S M ((maskTable ha k a j).read V))
    (hFactor : ∀ {I : Type} [Fintype I] [DecidableEq I] {L : E → I},
      (∀ j, MeasurableSet (L ⁻¹' {j})) → ∀ {r : ℝ} (hr : 0 < r), ∀ᶠ k in depth,
      ∀ a : ∀ i, Head (A i) (P i) (k i) → I, Strong (A := A) (P := P) (k := k) ρ π g L a →
        ∀ {d : ℕ → ℕ} (hd : d ≤ k) (T : Table (low Q d)) (i j : I),
        Reduces S M ((factorTable (A := A) (P := P) (I := I) β ha k a hr (raise hq hd T) i j).read V))
    {Z : Ultra.operators Wave.Layer} (hz : Wave.On V (patch Q) Z) :
    Local S M Y (Ultra.operator V Z) := by
  have hqp : region V (patch Q) (patch_fit hV Q) ≤ region V (patch P) (patch_fit hV P) :=
    region_mono (Eventually.of_forall fun p => Equator.Plane.block_mono le_rfl ((hq p.1).trans (ha p.1)))
  refine of_low β (A := Q) (M := M) (Y := Y) hU hV hΩ hcyc (fun _ h => hc _ (hqp h)) (fun _ h => hy _ (hqp h)) ?_ hz
  intro d T
  apply of_insertions β (A := P) hV hΩ hcyc hc hy
  intro ε hε
  let η := min (ε^2 / 15) 1
  have he : 0 < η := lt_min (by positivity) zero_lt_one
  obtain ⟨I,inst,dec,L,a,r,hr,J,hL,hJ⟩ := hprep η he (min_le_right _ _)
  obtain ⟨k,hk,href,hmask,hfactor⟩ :=
    depth_exists (hRef.and ((hMask hL).and (hFactor hL hr))) (d ⊔ J)
  obtain ⟨hd,hj⟩ := sup_le_iff.mp hk
  obtain ⟨hs,_,hv⟩ := hJ k hj
  let f (i : ℕ) := a i (k i)
  let R := insertionTable β ha k f hr
  refine ⟨k,R,R.norm_read V zero_le_one (.of_forall fun p => insertion_norm (XY.freeState (β p.1)) (ha p.1) (k p.1) (f p.1) hr),
    R.selfAdjoint ?_,?_,?_⟩
  · filter_upwards [fit hV P k] with p hp
    exact ⟨(low_bits hp.1).trans hp.2,insertion_star (XY.freeState (β p.1)) (ha p.1) (k p.1) (f p.1) r⟩
  · apply le_of_sq_le_sq _ hε.le
    refine (hv hU hV).trans ?_
    linarith only [show η ≤ ε^2 / 15 from min_le_left _ _]
  · rw [← raise_read hV hq hd T]
    exact sandwich_local β ha k f hV hr _ href (hfactor f hs hd T) (hmask f hs)
      (fun j => hy _ (low_mem hV (maskTable ha k f j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
