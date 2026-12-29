module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Depth
import Mathlib.Tactic.Linarith

/-! Enlarging a finite digit table does not alter its action on the
completed ultraproduct. Use this after selecting the precision of a cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

open MeasureTheory Recover
open Equator.Plane.Bridge (Config)
open Entry (Head)

variable {V : Ultrafilter Index} {U : Ultrafilter ℕ}
    {D F : Index → Finset Bit}

def Table.extend (T : Table D) (h : ∀ p, D p ⊆ F p) : Table F where
  matrix p := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern (F p))).symm
    (Wave.onRegion (h p) (T.matrix p))
  bounded := by
    obtain ⟨C,hC⟩ := T.bounded
    refine ⟨C,fun p => ?_⟩
    rw [← Matrix.l2_opNorm_toEuclideanCLM,StarAlgEquiv.apply_symm_apply,Edge.norm_onRegion]
    exact hC p

theorem Table.extend_read (T : Table D) (h : ∀ p, D p ⊆ F p)
    (he : ∀ᶠ p in V, F p ⊆ Patch.total p) : (T.extend h).read V = T.read V := by
  apply Ultra.operator_ext
  intro x
  unfold read
  rw [Ultra.operator_vector,Ultra.operator_vector]
  apply Ultra.vector_eq
  filter_upwards [he] with p hp
  simp only [Ultra.act_apply,(T.extend h).family_apply hp,T.family_apply ((h p).trans hp)]
  exact DFunLike.congr_fun (Edge.onRegion_trans (h p) hp (T.matrix p)) (x.val p)

variable {A P Q : Sites} {k d : ℕ → ℕ}

def raise (hq : ∀ i, Q i ⊆ A i) (hd : d ≤ k) (T : Table (low Q d)) : Table (low A k) :=
  T.extend fun p => Equator.Plane.block_mono (hd p.1) (hq p.1)

theorem raise_read (hV : (V : Filter Index) ≤ mesh U)
    (hq : ∀ i, Q i ⊆ A i) (hd : d ≤ k) (T : Table (low Q d)) :
    (raise hq hd T).read V = T.read V :=
  T.extend_read _ ((fit hV A k).mono fun _ hp => (low_bits hp.1).trans hp.2)

variable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → E}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {M B : VonNeumannAlgebra H}

set_option maxHeartbeats 1000000 in
theorem of_prepared (hU : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter Index) ≤ mesh U)
    (hΩ : S Ω = Ultra.vector V Wave.state)
    (hcyc : Dense {y : H | ∃ R : H →L[ℂ] H, R ∈ B ∧ y = R Ω})
    (hc : ∀ Z ∈ region V (patch P) (patch_fit hV P), pullback S Z ∈ B.commutant)
    (hy : ∀ Z ∈ region V (patch P) (patch_fit hV P), Commute Z Y)
    (hq : ∀ i, Q i ⊆ A i) (ha : ∀ i, A i ⊆ P i)
    (hprep : ∀ η : ℝ, 0 < η → η ≤ 1 → Prepared ρ ν π g ha η)
    (hRef : ∀ᶠ k in depth, Local S M Y ((referenceTable ν ha k).read V))
    (hMask : ∀ {I : Type} [Fintype I] [DecidableEq I] {L : E → I},
      (∀ j, MeasurableSet (L ⁻¹' {j})) → ∀ᶠ k in depth,
      ∀ a : ∀ i, Head (A i) (P i) (k i) → I, Strong (A := A) (P := P) (k := k) ρ π g L a →
        ∀ j, Reduces S M ((maskTable ha k a j).read V))
    (hFactor : ∀ {I : Type} [Fintype I] [DecidableEq I] {L : E → I},
      (∀ j, MeasurableSet (L ⁻¹' {j})) → ∀ {r : ℝ} (hr : 0 < r), ∀ᶠ k in depth,
      ∀ a : ∀ i, Head (A i) (P i) (k i) → I, Strong (A := A) (P := P) (k := k) ρ π g L a →
        ∀ {d : ℕ → ℕ} (hd : d ≤ k) (T : Table (low Q d)) (i j : I),
        Reduces S M ((factorTable (A := A) (P := P) (I := I) ν ha k a hr (raise hq hd T) i j).read V))
    {Z : Ultra.operators Wave.Layer} (hz : Wave.On V (patch Q) Z) :
    Local S M Y (Ultra.operator V Z) := by
  have hqp : region V (patch Q) (patch_fit hV Q) ≤ region V (patch P) (patch_fit hV P) :=
    region_mono (Eventually.of_forall fun p => Equator.Plane.block_mono le_rfl ((hq p.1).trans (ha p.1)))
  refine of_low (A := Q) (M := M) (Y := Y) hU hV hΩ hcyc (fun _ h => hc _ (hqp h)) (fun _ h => hy _ (hqp h)) ?_ hz
  intro d T
  apply of_insertions (A := P) hV hΩ hcyc hc hy
  intro ε hε
  let η := min (ε^2 / 15) 1
  have he : 0 < η := lt_min (by positivity) zero_lt_one
  obtain ⟨I,inst,dec,L,a,r,hr,J,hL,hJ⟩ := hprep η he (min_le_right _ _)
  obtain ⟨k,hk,href,hmask,hfactor⟩ :=
    depth_exists (hRef.and ((hMask hL).and (hFactor hL hr))) (d ⊔ J)
  obtain ⟨hd,hj⟩ := sup_le_iff.mp hk
  obtain ⟨hs,_,hv⟩ := hJ k hj
  let f (i : ℕ) := a i (k i)
  let R := insertionTable ν ha k f hr
  refine ⟨k,R,R.norm_read V zero_le_one (.of_forall fun p => insertion_norm ν (ha p.1) (k p.1) (f p.1) hr),
    R.selfAdjoint ?_,?_,?_⟩
  · filter_upwards [fit hV P k] with p hp
    exact ⟨(low_bits hp.1).trans hp.2,insertion_star ν (ha p.1) (k p.1) (f p.1) r⟩
  · apply le_of_sq_le_sq _ hε.le
    refine (hv hU hV).trans ?_
    linarith only [show η ≤ ε^2 / 15 from min_le_left _ _]
  · rw [← raise_read hV hq hd T]
    exact sandwich_local ν ha k f hV hr _ href (hfactor f hs hd T) (hmask f hs)
      (fun j => hy _ (low_mem hV (maskTable ha k f j)))

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
