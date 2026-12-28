module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Charge

/-!
# A nonzero current response

Compare the two color orders of a pair of spins. A sphere around the
first spin encloses opposite charges, so the antisymmetric three-point
function of every lattice limit is nonzero somewhere.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian Scaling QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Set
open QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Lattice.Bound (IsLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing} {H : Mixed}

private def base : Config 2 2 := ![0, (2 : ℝ) • axis 0]

private theorem radius_second : radius ((2 : ℝ) • axis 0 : Point 2) = 2 := by
  rw [Stress.Geometry.radius_smul zero_le_two]
  simp [radius, axis, Pi.single_apply]

private theorem radius_first : radius (0 : Point 2) = 0 := by simp [radius]

private theorem base_injective : Function.Injective base := by
  have h : (0 : Point 2) ≠ (2 : ℝ) • axis 0 := fun h => by
    have := congrArg radius h
    rw [radius_first, radius_second] at this
    norm_num at this
  intro j k hj
  fin_cases j <;> fin_cases k
  · rfl
  · exact (h hj).elim
  · exact (h hj.symm).elim
  · rfl

private theorem flux_value (hν : IsFreeBoundaryState betaChi ν) (hH : IsLimit ν z a H)
    (ha : Vanishing a) (l : Fin 2 → Label) :
    -(3 / 1) * (∫ x in {x : Point 2 | radius x < 1},
        projected (fun i p => H 3 (Fin.cons (vector i) l) (Fin.cons p base)) 0 1 x) =
      H 2 (Function.update l 0 (vary (l 0))) base := by
  have hr : ∀ k : Fin 2, radius (base k - 0) ≠ 1 := by
    intro k
    rw [sub_zero]
    fin_cases k
    · exact radius_first.trans_ne zero_ne_one
    · exact radius_second.trans_ne (by norm_num)
  have h := (limit_charge hν hH ha () 2 l base base_injective 0 1 one_pos hr).2
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
  refine h.trans ((Fin.sum_univ_two _).trans ?_)
  have h₀ : radius (base 0 - 0) < 1 := by
    rw [sub_zero]
    exact radius_first.trans_lt one_pos
  have h₁ : ¬radius (base 1 - 0) < 1 := by
    rw [sub_zero]
    exact not_lt.mpr (radius_second.ge.trans' one_le_two)
  simp only [h₀, h₁, ite_true, ite_false, add_zero]

private theorem pair_value (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hH : IsLimit ν z a H) (ha : Vanishing a)
    (i : Fin 2) : H 2 ![spin i, spin i] base = 2 ^ (-2 * Δ) := by
  have hm := hH.magnetic hν hS h ha ![i, i] base_injective
  have hl : spin ∘ ![i, i] = ![spin i, spin i] := by
    funext k
    fin_cases k <;> rfl
  rw [hl] at hm
  have hn : (0 : Point 2) ≠ (2 : ℝ) • axis 0 := base_injective.ne (a₁ := 0) (a₂ := 1) zero_ne_one
  have ht := (h.normalization i i 0 ((2 : ℝ) • axis 0) hn).trans (ite_eq_left rfl)
  refine hm.trans (ht.trans ?_)
  change radius (0 - (2 : ℝ) • axis 0 : Point 2) ^ (-2 * Δ) = _
  rw [zero_sub, Stress.Geometry.radius_neg, radius_second]

/-- The two color orders do not agree at every separated triple. -/
theorem exists_response (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hH : IsLimit ν z a H) (ha : Vanishing a) :
    ∃ (i : Fin 3) (u x y : Point 2), Function.Injective ![u, x, y] ∧
      H 3 ![vector i, spin 0, spin 1] ![u, x, y] -
        H 3 ![vector i, spin 1, spin 0] ![u, x, y] ≠ 0 := by
  by_contra! hz
  have he : projected (fun i p => H 3 (Fin.cons (vector i) ![spin 0, spin 1])
        (Fin.cons p base)) 0 1 =
      projected (fun i p => H 3 (Fin.cons (vector i) ![spin 1, spin 0])
        (Fin.cons p base)) 0 1 := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases unit_cases x with h₀ | h₁
    · rw [h₀, Pi.zero_apply, zero_mul, zero_mul]
    · refine congrArg _ (sub_eq_zero.mp (hz i _ 0 ((2 : ℝ) • axis 0) ?_))
      refine cons_injective base_injective fun k hk => ?_
      have hr := radius_projected (c := 0) one_pos h₁
      rw [hk, sub_zero] at hr
      fin_cases k
      · exact zero_ne_one (radius_first.symm.trans hr)
      · exact absurd (radius_second.symm.trans hr) (by norm_num)
  have h₀ := flux_value hν hH ha ![spin 0, spin 1]
  have h₁ := flux_value hν hH ha ![spin 1, spin 0]
  rw [he, h₁] at h₀
  have hv₀ : vary (spin 0) = .inl (-Pi.single 1 1) := by
    refine congrArg Sum.inl (funext fun k => ?_)
    fin_cases k <;> simp
  have hv₁ : vary (spin 1) = spin 0 := by
    refine congrArg Sum.inl (funext fun k => ?_)
    fin_cases k <;> simp
  have hu (c b d : Label) : Function.update ![b, d] 0 c = ![c, d] := by
    funext k
    fin_cases k <;> rfl
  have hl := (hH.spin_linear 2 ![spin 0, spin 1] base 0).map_neg (Pi.single 1 1)
  simp only [hu, Matrix.cons_val_zero, hv₀, hv₁] at h₀ hl
  rw [hl] at h₀
  change H 2 ![spin 0, spin 0] base = -H 2 ![spin 1, spin 1] base at h₀
  rw [pair_value hν hS h hH ha, pair_value hν hS h hH ha] at h₀
  have hp : (0 : ℝ) < 2 ^ (-2 * Δ) := Real.rpow_pos_of_pos two_pos _
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
