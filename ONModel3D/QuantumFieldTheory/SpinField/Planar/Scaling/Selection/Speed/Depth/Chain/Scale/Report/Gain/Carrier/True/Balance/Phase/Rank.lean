module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Truncate
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! A rank in one period coordinates the local posterior draws. Its
range has cubic size in the trial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

open Finset Filter StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

def earlier (p n : ℕ) (i : Site) : Finset (Cell (period p n)) :=
  univ.filter fun x => address p (lift x) < address p (lift (residue (period p n) i))

theorem count_lt {p n : ℕ} {x y : Site}
    (hb : ∀ k, (y k - x k).natAbs < period p n + 1)
    (hxy : address p x < address p y) : (earlier p n x).card < (earlier p n y).card := by
  have h := compare_lifts hb hxy
  refine card_lt_card ⟨fun a ha => ?_,fun he => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans h⟩
  · have ht := he (mem_filter.mpr ⟨mem_univ _,h⟩ :
      residue (period p n) x ∈ earlier p n y)
    exact lt_irrefl _ (mem_filter.mp ht).2

/-- All close pairs respect the full order in a palette of cubic size. -/
theorem coloring (p : ℕ) : ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ᶠ L : ℕ in atTop,
    ∃ f : Site → ℕ, (∀ i, f i ≤ C₀*L^3) ∧
      (∀ i j, i ∈ move j (box (2*L)) → address p i < address p j → f i < f j) := by
  refine ⟨4^3,by decide,?_⟩
  filter_upwards [eventually_ge_atTop (p+1)] with L hL
  obtain ⟨n,hlo,hhi⟩ := locate p L (by omega)
  refine ⟨fun i => (earlier p n i).card,fun i => ?_,fun i j hi hij => count_lt ?_ hij⟩
  · refine (card_le_univ _).trans ?_
    change Fintype.card (Fin 3 → ZMod (period p n + 1)) ≤ 4^3*L^3
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,← mul_pow]
    exact Nat.pow_le_pow_left hhi _
  · have h : i-j ∈ box (2*L) := (mem_move j (i-j)).mp (by simpa using hi)
    intro k
    have h' := (box_mem_iff _ _).mp h k
    rw [Pi.sub_apply] at h'
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase
end
