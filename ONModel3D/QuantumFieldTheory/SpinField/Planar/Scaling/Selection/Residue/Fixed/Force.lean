module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Coordinate

/-! Convert a real formal multilinear series to ordinary complex scalar
entries in a basis. Summing the ordered words automatically collects
all permutations, so no symmetry convention is imposed on the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc UniqueCFT.Rigidity.Approx
open Selection.Path.Series (trim trim_eq trim_series)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (b : Basis ι ℝ X)

private theorem scalar_of_series {A : FormalMultilinearSeries ℝ (ι → ℝ) ℝ}
    {f : (ι → ℝ) → ℝ} (h : HasFPowerSeriesAt f A 0) :
    MvPowerSeries.map (algebraMap ℝ ℂ) (taylor A) = scalar f := by
  obtain ⟨r, hr⟩ := h
  have hc := conv_of_radius A (hr.r_pos.trans_le hr.r_le)
  apply Conv.eval_injective hc (conv_taylor hr.analyticAt)
  filter_upwards [hc.homogeneous, hr.hasFPowerSeriesAt.eventually_hasSum,
    eval_taylor hr.analyticAt] with x hx he h₁
  rw [zero_add] at he
  simp only [diagonal_level] at hx
  exact (hx.unique (Complex.hasSum_ofReal.mpr he)).trans h₁.symm

def row (p : FormalMultilinearSeries ℝ X X) (i : ι) :
    FormalMultilinearSeries ℝ (ι → ℝ) ℝ :=
  (b.coord i).toContinuousLinearMap.compFormalMultilinearSeries
    (p.compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap)

def force (p : FormalMultilinearSeries ℝ X X) (i : ι) : MvPowerSeries ι ℂ :=
  MvPowerSeries.map (algebraMap ℝ ℂ) (taylor (row b p i))

theorem force_of_series {p : FormalMultilinearSeries ℝ X X} {f : X → X}
    (hp : HasFPowerSeriesAt f p 0) (i : ι) :
    force b p i = scalar (residual b f i) := by
  apply scalar_of_series
  have hp' : HasFPowerSeriesAt f p (b.equivFunL.symm.toContinuousLinearMap 0) := by
    rwa [map_zero]
  obtain ⟨r, hr⟩ := hp'.compContinuousLinearMap
  exact ((b.coord i).toContinuousLinearMap.comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt

theorem force_encodes (p : FormalMultilinearSeries ℝ X X) : Encodes b (force b p) p := by
  intro n i d hd
  rw [← force_of_series b (trim_series p n)]
  have he : row b p i d.degree = row b (trim p n) i d.degree := by
    ext x
    change b.repr (p d.degree (b.equivFunL.symm.toContinuousLinearMap ∘ x)) i =
      b.repr (trim p n d.degree (b.equivFunL.symm.toContinuousLinearMap ∘ x)) i
    rw [trim_eq (Nat.le_of_lt_succ hd)]
  simp only [force, MvPowerSeries.coeff_map, coeff_taylor _ (d := d) rfl, he]

theorem force_real (p : FormalMultilinearSeries ℝ X X) (i : ι) (d : ι →₀ ℕ) :
    (MvPowerSeries.coeff d (force b p i)).im = 0 := real_taylor _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
end
