module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Repeated
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Free
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Result

/-! The remaining hypotheses are the two continuous-test comparisons of
os/vector/bridge.md, lines 21–61. The reverse entropy term in lines 63–95
is discharged by the finite-block estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram Prism LayerChain
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β E ε : ℝ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {B D : Finset Site}

variable {hij : i ≠ j}

/-- The three-row lower bound uses independent wired references.
The two-row upper bound uses free references. The padding is chosen
before the growing square, and the two angle domains may differ. -/
def Windows (hij : i ≠ j) (β : ℝ) (k : Fin 3)
    (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∃ r : ℕ, ∀ᶠ L : ℕ in atTop,
    ∃ (t : ℤ) (D S : Finset Site), (∀ x ∈ face k L, Patch.cell w x ⊆ D) ∧ face k L ⊆ S ∧
      TripleLower k (face k L) t (t+1+r) (t+(2*r:ℕ)+2) μ
        ((wiredAngles hij β D).update hij μ) (ε * (face k L).card) ∧
      PairUpper k (face k L) t (t+(2*r:ℕ)+2) μ
        ((freeAngles i j β S).update hij μ) (ε * (face k L).card)

theorem Windows.products (h : Windows hij β k μ) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) : Products β k μ := by
  intro ε hε
  obtain ⟨w,⟨r,hw⟩,he⟩ := ((h ε hε).and (wired_bound hij hβ hm ht hg hε)).exists
  refine ⟨r,?_⟩
  filter_upwards [hw] with L hL
  obtain ⟨t,D,S,hd,hs,hl,hu⟩ := hL
  have g : face k L ⊆ D := fun x hx => hd x hx (Patch.self_mem_cell w x)
  obtain ⟨P⟩ := (wiredAngles hij β D).row_density hij hg g
  obtain ⟨Q⟩ := (freeAngles i j β S).row_density hij hg hs
  obtain ⟨R⟩ := rows_nonempty (k := k) (B := face k L) ht hg
    (fun _ hx => (Finset.mem_filter.mp hx).2) (show t < t+1+r by omega)
    (show t+1+r < t+(2*r:ℕ)+2 by omega)
  exact ⟨t,R,R.comparison P Q hg hl hu (he hd)⟩

theorem eq_of_windows (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (h : Windows hij β k (isotropicState N β)) (hg : IsGibbsState β μ)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) μ = μ) :
    μ = isotropicState N β := by
  have hu := isotropicState_spec N β
  exact eq_of_products_of_zero hβ hz (h.products hβ hz hu.1 hu.2.1) hg ht

theorem critical_eq_of_windows (hN : 2 ≤ N.val)
    (h : Windows hij (criticalBeta N) k (isotropicState N (criticalBeta N)))
    (hg : IsGibbsState (criticalBeta N) μ)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) μ = μ) :
    μ = isotropicState N (criticalBeta N) :=
  eq_of_windows (criticalBeta_pos N) (zero_at_critical_of_two_le hN) h hg ht

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
