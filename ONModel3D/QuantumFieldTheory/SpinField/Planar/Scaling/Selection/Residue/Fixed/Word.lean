module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit

/-! The scalar force at a fixed position is the difference of the
finite detector sums at two adjacent layers. Only pattern probabilities
of the detector support enter the coefficient limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open Filter Module Finset Reference UniqueCFT.Rigidity.Approx
open scoped Topology Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ X A : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype A]
  {l : Filter σ} (b : Basis ι ℝ X) (D : Detector A X)

def word (p : FormalMultilinearSeries ℝ X ℝ) : MvPowerSeries ι ℂ :=
  MvPowerSeries.map (algebraMap ℝ ℂ)
    (taylor (p.compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap))

def reading (q : (↥D.sites → A) → MvPowerSeries ι ℂ) (i : ι) : MvPowerSeries ι ℂ :=
  ∑ x, q x * MvPowerSeries.C (b.repr (D.test x) i : ℂ)

theorem force_sub (p q : FormalMultilinearSeries ℝ X X) (i : ι) :
    force b (p-q) i = force b p i - force b q i := by
  ext d
  have he {n : ℕ} (x : Fin n → ι → ℝ) :
      row b (p-q) i n x = row b p i n x - row b q i n x := by
    let z := b.equivFunL.symm.toContinuousLinearMap ∘ x
    change b.repr (p n z - q n z) i = b.repr (p n z) i - b.repr (q n z) i
    rw [map_sub, Finsupp.sub_apply]
  simp only [force, map_sub, MvPowerSeries.coeff_map, coeff_taylor _ (d := d) rfl, he,
    sum_sub_distrib]

theorem force_series (u : Reference.Expansion σ A X) (s : σ) (i : ι) :
    force b (D.series u s) i = reading b D (fun x => word b (u D.sites x s)) i := by
  ext d
  have he {n : ℕ} (z : Fin n → ι → ℝ) :
      row b (D.series u s) i n z = ∑ x, (u D.sites x s).compContinuousLinearMap
        b.equivFunL.symm.toContinuousLinearMap n z * b.repr (D.test x) i := by
    let y := b.equivFunL.symm.toContinuousLinearMap ∘ z
    change b.repr (D.series u s n y) i = _
    rw [Detector.series, _root_.sum_apply, map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun x _ => ?_
    change b.repr (u D.sites x s n y • D.test x) i = u D.sites x s n y * _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [force, reading, word, map_sum, MvPowerSeries.coeff_map, MvPowerSeries.coeff_mul_C,
    coeff_taylor _ (d := d) rfl, he, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => map_mul _ _ _

variable {b D}

def Words (l : Filter σ) (b : Basis ι ℝ X) (D : Detector A X) (u : Reference.Expansion σ A X)
    (q : (↥D.sites → A) → MvPowerSeries ι ℂ) : Prop :=
  ∀ x d, Tendsto (fun s => MvPowerSeries.coeff d (word b (u D.sites x s))) l
    (𝓝 (MvPowerSeries.coeff d (q x)))

variable {u v : Reference.Expansion σ A X} {p q : (↥D.sites → A) → MvPowerSeries ι ℂ}

theorem Words.read (h : Words l b D u p) :
    Converges l b (reading b D p) (D.series u) := by
  intro i d
  simp only [force_series, reading, map_sum, MvPowerSeries.coeff_mul_C]
  apply tendsto_finsetSum
  exact fun x _ => (h x d).mul_const _

theorem Words.drift {g : σ → FormalMultilinearSeries ℝ X X}
    (hp : Words l b D u p) (hq : Words l b D v q)
    (he : ∀ᶠ s in l, g s = D.series v s - D.series u s) :
    Converges l b (reading b D q - reading b D p) g := by
  intro i d
  rw [Pi.sub_apply, map_sub]
  refine ((hq.read i d).sub (hp.read i d)).congr' ?_
  filter_upwards [he] with s hs
  rw [hs, force_sub, map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
end
