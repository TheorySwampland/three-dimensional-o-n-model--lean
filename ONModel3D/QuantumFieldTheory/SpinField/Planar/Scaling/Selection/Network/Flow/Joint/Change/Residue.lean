module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Equation

/-! The normalized columns have the measured residue. The inverse
period is unipotent at every finite stationary order, with the actual
cutoff as a bound on the nilpotence index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Letter.Period Letter.Period.Magnetic.Germ
open MvPowerSeries IsLocalRing Filter
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail maximal_series)
open scoped Classical Matrix Topology

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem array_nilpotent [dτ : DecidableEq τ] {A : (ι → ℝ) → (τ → ℝ) →L[ℝ] τ → ℝ} (ha : A 0 = 1) :
    (array Z M A - 1)^(M+1) = 0 := by
  have hs := Subsingleton.elim dτ (fun a b : τ => Classical.propDecidable (a = b))
  cases hs.symm
  let U : Matrix τ τ (MvPowerSeries ι ℝ) :=
    Matrix.of fun i j => formal (fun z => A z (Pi.single j 1) i)
  let ideal := maximalIdeal (MvPowerSeries ι ℝ)
  have hc (i j : τ) : (U - 1) i j ∈ ideal := by
    apply maximal_series.mpr
    unfold U
    rw [Matrix.sub_apply,map_sub,Matrix.of_apply,constant,ha]
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  have hm (k : ℕ) (i j : τ) : ((U - 1)^k) i j ∈ ideal^k := by
    induction k generalizing j with
    | zero => rw [pow_zero,pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply]
      exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih l) (hc l j)
  let f := ((Separated.project Z M).comp (read Z M)).toRingHom
  change (f.mapMatrix U - 1)^(M+1) = 0
  rw [← map_one f.mapMatrix,← map_sub,← map_pow]
  ext i j
  have hz : read Z M (((U-1)^(M+1)) i j) = 0 := read_tail Z M (hm _ i j)
  exact (congrArg (Separated.project Z M) hz).trans (map_zero _)

theorem left_inverse {σ : Type} [Fintype σ] [dσ : DecidableEq σ] {A : (ι → ℝ) → (σ → ℝ) →L[ℝ] τ → ℝ}
    (ha : AnalyticAt ℝ A 0) {P : (τ → ℝ) →L[ℝ] σ → ℝ}
    (h : ∀ᶠ z in 𝓝 0, P.comp (A z) = 1) :
    realArray Z M P * array Z M A = 1 := by
  have hs := Subsingleton.elim dσ (fun a b : σ => Classical.propDecidable (a = b))
  cases hs.symm
  ext i j
  let y := fun z => A z (Pi.single j 1)
  have hy : AnalyticAt ℝ y 0 := analytic_apply ha analyticAt_const
  have hh : Slot.Grid.vector Z M (fun z => P (y z)) = Pi.single j 1 := by
    refine Eq.trans ?_ (sampled_single Z M j)
    funext k
    apply Slot.Grid.congr
    filter_upwards [h] with z hz
    exact congrArg (fun L : (σ → ℝ) →L[ℝ] σ → ℝ => L (Pi.single j 1) k) hz
  rw [real_apply Z M P hy] at hh
  change (realArray Z M P *ᵥ Slot.Grid.vector Z M y) i = _
  rw [hh,Matrix.one_apply,Pi.single_apply]

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {u : Wide} (d : s.PeriodData)
    {x : (ι → ℝ) → Table.Map F.Tone} (hx₀ : x 0 = F.slice o u.width)
    (hz : ∀ i, constantCoeff (Z i) = 0)

include d hx₀

theorem solution_residue :
    (array Z M (solution s u ∘ x)).map (Separated.residue hz) =
      Matrix.of (fun i j => entry i j d.column) := by
  ext i j
  rw [Matrix.map_apply,array,Matrix.of_apply,sample_zero,Function.comp_apply,hx₀,solution_base u d]
  rfl

theorem power_residue : (array Z M (power s u ∘ x)).map (Separated.residue hz) = 1 := by
  ext i j
  rw [Matrix.map_apply,array,Matrix.of_apply,sample_zero,Function.comp_apply,hx₀,power_base u d]
  simp [Matrix.one_apply,Pi.single_apply]

theorem power_nilpotent : (array Z M (power s u ∘ x) - 1)^(M+1) = 0 :=
  array_nilpotent Z M (A := power s u ∘ x) (by rw [Function.comp_apply,hx₀,power_base u d])

theorem normalized (hx : AnalyticAt ℝ x 0) :
    realArray Z M d.project * array Z M (solution s u ∘ x) = 1 := by
  have ht := hx.continuousAt.tendsto
  rw [hx₀] at ht
  exact left_inverse Z M (P := d.project) ((solution_analytic s u).comp_of_eq hx hx₀)
    ((ht.eventually (satisfies u d)).mono fun _ h => h.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
