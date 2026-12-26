module

public import ONModel3D.StatisticalMechanics.Susceptibility.Disjoint.Product
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Coupling

/-! Delete all couplings except those inside the chosen regions, including
only the field on those regions. No vertex or bond is retained twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint

open PhaseDiagram FixedCenter.Large.Plane
open Stiffness.Slab (table_ratio_mono)

variable {N : ℕ+} {V E I : Type} [DecidableEq V] (i j : Fin N) (u v : E → V)
  (J : E → ℝ) (h : ℝ) (σ : V → Spin N)

def inside (S : Finset V) : E ⊕ V → ℝ :=
  coupling i j u v (Board.restrict u v J S) (fun z => if z ∈ S then h else 0) σ

theorem inside_eq (S : Finset V) (l : E ⊕ V) :
    inside i j u v J h σ S l =
      if Sum.elim u id l ∈ S ∧ Sum.elim v id l ∈ S
      then coupling i j u v J (fun _ => h) σ l else 0 := by
  cases l <;> simp [inside, Board.restrict, coupling, ite_mul]
  rfl

theorem charge_local (S : Finset V) (l : E ⊕ V) (hl : inside i j u v J h σ S l ≠ 0)
    (z w : V → Circle) (hz : ∀ x ∈ S, z x = w x) : charge u v l z = charge u v l w := by
  rw [inside_eq] at hl
  split_ifs at hl with he
  · cases l with
    | inl e => rw [charge_edge, charge_edge, hz (u e) he.1, hz (v e) he.2]
    | inr x => rw [charge_site, charge_site, hz x he.1]
  · exact (hl rfl).elim

variable {J h}

theorem inside_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : 0 ≤ h) (S : Finset V) (l : E ⊕ V) :
    0 ≤ inside i j u v J h σ S l := by
  rw [inside_eq]
  exact ite_nonneg (coupling_nonneg u v hJ (fun _ => hh) _ _) le_rfl

variable [Fintype I] (S : I → Finset V)
  (hd : ∀ x y, x ≠ y → _root_.Disjoint (S x) (S y))

include hd

theorem sum_le (hJ : ∀ e, 0 ≤ J e) (hh : 0 ≤ h) (l : E ⊕ V) :
    ∑ x, inside i j u v J h σ (S x) l ≤ coupling i j u v J (fun _ => h) σ l := by
  have hp : 0 ≤ coupling i j u v J (fun _ => h) σ l :=
    coupling_nonneg u v hJ (fun _ => hh) _ _
  simp only [inside_eq]
  by_cases he : ∃ x, Sum.elim u id l ∈ S x ∧ Sum.elim v id l ∈ S x
  · obtain ⟨x,hx⟩ := he
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left hx]
    · intro y _ hy
      exact ite_eq_right (fun h => Finset.disjoint_left.mp (hd x y (Ne.symm hy)) hx.1 h.1)
    · simp
  · rw [Finset.sum_eq_zero fun x _ => ite_eq_right (not_exists.mp he x)]
    exact hp

variable [Fintype V] [Fintype E]

theorem comparison (hJ : ∀ e, 0 ≤ J e) (hh : 0 ≤ h) (a : E → ℝ) :
    (∏ x, localRatio i j u v (Board.restrict u v J (S x))
      (fun z => if z ∈ S x then h else 0) a σ) ≤
      localRatio i j u v J (fun _ => h) a σ := by
  let A (x : I) := inside i j u v J h σ (S x)
  have hA (x : I) (l : E ⊕ V) : 0 ≤ A x l := inside_nonneg i j u v σ hJ hh _ _
  have hsum (l : E ⊕ V) : 0 ≤ ∑ x, A x l := Finset.sum_nonneg fun x _ => hA x l
  have hprod := ratio_prod (charge u v) A (Sum.elim a 0) S hd
    (fun x => charge_local i j u v J h σ (S x)) hA
  exact hprod.symm.trans_le (table_ratio_mono (charge u v) hsum (sum_le i j u v σ S hd hJ hh) _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint
end
