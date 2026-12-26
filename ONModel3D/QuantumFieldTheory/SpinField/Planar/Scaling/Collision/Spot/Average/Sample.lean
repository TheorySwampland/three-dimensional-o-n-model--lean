module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation.Weight

/-! Each insertion has its own sample, possibly empty. Use the
single-insertion formula on each factor before distributing the
product of sums over the dependent choice of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Average

open Critical QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Split.Translation

variable {k : ℕ} {S : LatticeFamily} {a : Spacing} {f : Fin k → RealTest}
    {s : Fin k → Finset Site}

abbrev Picks (s : Fin k → Finset Site) := ∀ i, ↥(s i)

def sites (u : Picks s) (i : Fin k) : Site := (u i).val

def score (a : Spacing) (f : Fin k → RealTest) (u : Picks s) : ℝ :=
  ∏ i, Split.Translation.weight a (f i) (fun _ : Fin 1 => u i)

theorem score_nonneg {x : Fin k → Point 2} {δ : ℝ}
    (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ) (u : Picks s) :
    0 ≤ score a f u :=
  Finset.prod_nonneg fun i _ => Split.Translation.weight_nonneg a (hf i) _

theorem score_sum (hs : ∀ i, Sample a (f i) (s i)) :
    ∑ u : Picks s, score a f u = ∏ i, gridMass a (f i) := by
  refine (Fintype.prod_sum (fun (i : Fin k) (x : ↥(s i)) =>
    Split.Translation.weight a (f i) (fun _ : Fin 1 => x))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := weight_sum (hs i) 1
  rw [pow_one, ← (Equiv.funUnique (Fin 1) ↥(s i)).symm.sum_comp] at h
  exact h

theorem magnetic_product (hS : IsRawField S) (z : UnitFn)
    (hs : ∀ i, Sample a (f i) (s i)) (σ : SpinConfiguration 2) :
    (∏ i, magnetic ((z a).val • S a σ) (f i)) =
      ∑ u : Picks s, (score a f u : ℂ) * row (z a).val (sites u) σ := by
  have hm (i : Fin k) : magnetic ((z a).val • S a σ) (f i) =
      ∑ x : ↥(s i), (Split.Translation.weight a (f i) (fun _ : Fin 1 => x) : ℂ) *
        (((z a).val : ℂ) * (XY.point (σ x.val) : ℂ)) := by
    have h := magnetic_power_base hS z (hs i) σ 1
    rw [← (Equiv.funUnique (Fin 1) ↥(s i)).symm.sum_comp] at h
    simp only [pow_one, row, Fin.prod_univ_one] at h
    exact h
  simp_rw [hm]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ => by
    simp only [Finset.prod_mul_distrib, Fin.prod_const, score, sites, row,
      Complex.ofReal_prod, Complex.ofReal_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Average
end
