module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Outside

/-! Open a marked angular trial on the periodic physical face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Light.Slab
open NonGaussian (betaChi)
open Recovery.Plane.Balance.Heat.Board
open Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports state_vertical)
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

open UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Angular (sectionAt matrixPeriod edgeNeighbourhood)

variable {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] [DecidableEq P]
    {d : Double X} {e : Double Y} {n b k : ℕ} {B C : ℕ+}
    {γ : ∀ j, d.Cut j ≃ e.Cut j} {s t : Finset Bit}

theorem reindex_trial {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I ≃ J) (K X Y : Matrix J J ℂ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :
    ‖trial K X Y p m L‖ =
    ‖trial (K.submatrix a a) (X.submatrix a a) (Y.submatrix a a) p m L‖ := by
  let T := reindexStarAlgEquiv ℂ ℂ a.symm
  rw [← StarAlgEquiv.norm_map T]
  change ‖T (trial K X Y p m L)‖ = ‖trial (T K) (T X) (T Y) p m L‖
  simp only [trial,map_sum,map_smul,apply_ite T,map_mul,map_pow]

namespace Side

/-- The actual digit matrix on the translated periodic section. -/
def placed (a : Sweep.Site) (hfit : ∀ j ∈ s, j.2 < n) (M : Matrix (Row s) (Row s) ℂ) :
    Matrix (Flat.Layer n B C) (Flat.Layer n B C) ℂ :=
  matrixPeriod (sectionAt (sectionAt (0 : Flat.Section B C) a)) hfit M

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
    let V := emptyPanel e n b k q' w⁻¹
    let R : Plate.Probe n := ⟨s,M,hs,hM,false⟩
    ‖trial (Flat.layer n B C) (placed a hs M) (placed a ht N) p m L‖^2 ≤
      ‖interior d n b k q w (fun u v => R.read (u ∘ r) (v ∘ r)) p m L‖ * ‖V * Vᵀ‖ := by
  intro V R
  let φ := sectionAt (sectionAt (0 : Flat.Section B C) a)
  let A := matrixPeriod φ hs M
  let K := Flat.layer n B C
  let B' := matrixPeriod φ ht N
  let T := reindexStarAlgEquiv ℂ ℂ (state n E).symm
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
  rw [reindex_trial (state n E)]
  change ‖trial (T K) (T A) (T B') p m L‖ ^ 2 ≤ _
  rw [hB]
  refine trial_le h q q' he (T A) D hc (hD.trans hN)
    (fun u v => R.read (u ∘ r) (v ∘ r)) ?_ p m L hL hl w hw
  intro u v
  change (T K) u v * R.read (u.1 ∘ r) (v.1 ∘ r) = (T A * T K) u v
  rw [← map_mul]
  exact marked_read E a hs hi r hr M hM u v

end Side

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
