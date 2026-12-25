module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Covariance

/-! The covariance of the two blocks with an amplitude is a sum of three-point
functions with one double label, discovery/front.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Growth (triple table labels)
open Growth.Chain (table_eq continuous_labels)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {S : Finset Site} {f : Site → ℝ} {x : Site}

theorem single_apply (x : Site) (σ : SpinConfiguration N) (k : Fin N) :
    weightedSpin {x} (fun _ => 1) σ k = (σ x).val k := by
  rw [weightedSpin_apply, Finset.sum_singleton, one_mul]

theorem square_sum (s : Spin N) : ∑ k, s.val k ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq s.val
  have hs : ‖s.val‖ = 1 := by simp
  rw [hs] at h
  simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm

theorem amp_plane (i j : Fin N) (x : Site) : amp i j x =
    fun σ : SpinConfiguration N => plane {x} (fun _ => 1) i j σ + -(2 / N) := funext fun σ => by
  rw [plane, single_apply, single_apply, amp]
  ring

theorem amp_others (hij : i ≠ j) (x : Site) : amp i j x =
    fun σ : SpinConfiguration N => others {x} (fun _ => 1) i j σ + (1 - 2 / N) := funext fun σ => by
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k ≠ i ∧ k ≠ j)
    fun k => (σ x).val k ^ 2
  have h3 : (Finset.univ.filter fun k : Fin N => ¬(k ≠ i ∧ k ≠ j)) = {i,j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [h3, Finset.sum_pair hij, square_sum] at h1
  simp only [others, single_apply, amp]
  linarith

theorem single_mean (h : IsSpinSymmetric ν) (i : Fin N) (x : Site) :
    (∫ σ, weightedSpin {x} (fun _ => 1) σ i ^ 2 ∂ν.toMeasure) = 1 / N := by
  have h1 : (∫ σ, (∑ k, weightedSpin {x} (fun _ => 1) σ k ^ 2) ∂ν.toMeasure) = 1 := by
    simp only [single_apply, square_sum, integral_const, probReal_univ, one_smul]
  rw [mean_sum _ (cont_sq _ _), Finset.sum_congr rfl fun k _ => mean_square h k i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [eq_div_iff (by exact_mod_cast N.pos.ne'), mul_comm]
  exact h1

/-- The mixed moments with one site add up to the second moment. -/
theorem mixed_single (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    mixed ν S f {x} (fun _ => 1) i i + (N - 1) * mixed ν S f {x} (fun _ => 1) i j =
      ∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure := by
  have h1 : (∑ k, mixed ν S f {x} (fun _ => 1) i k) =
      ∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure := by
    unfold mixed
    rw [← mean_sum _ (cont_mixed S f _ _ i)]
    simp only [← Finset.mul_sum, single_apply, square_sum, mul_one]
  rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [Finset.sum_congr rfl fun k hk => mixed_off h hij (Finset.ne_of_mem_erase hk).symm,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred N.pos]

/-- The real part of a table with one double label. -/
theorem label_re (x u v : Site) (σ : SpinConfiguration N) :
    (labels i j {x,x} {u,v} σ).re =
      ((σ x).val i ^ 2 - (σ x).val j ^ 2) *
        ((σ u).val i * (σ v).val i - (σ u).val j * (σ v).val j) +
      2 * ((σ x).val i * (σ x).val j) *
        ((σ u).val i * (σ v).val j + (σ u).val j * (σ v).val i) := by
  simp only [labels, coord, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im]
  ring

/-- The sum of the three-point functions with real weights. -/
theorem triple_weighted (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    ∑ u ∈ S, ∑ v ∈ S, f u * f v * triple i j ν x u v =
      4 * (mixed ν S f {x} (fun _ => 1) i i - mixed ν S f {x} (fun _ => 1) i j) := by
  have hc (u v : Site) : Continuous fun σ : SpinConfiguration N => (labels i j {x,x} {u,v} σ).re :=
    Complex.continuous_re.comp (continuous_labels i j _ _)
  have h1 : ∑ u ∈ S, ∑ v ∈ S, f u * f v * triple i j ν x u v =
      ∫ σ, (∑ u ∈ S, ∑ v ∈ S, f u * f v * (labels i j {x,x} {u,v} σ).re) ∂ν.toMeasure := by
    have h2 (u v : Site) : Continuous fun σ : SpinConfiguration N =>
        f u * f v * (labels i j {x,x} {u,v} σ).re := continuous_const.mul (hc u v)
    have h3 (u : Site) : Continuous fun σ : SpinConfiguration N =>
        ∑ v ∈ S, f u * f v * (labels i j {x,x} {u,v} σ).re := continuous_finsetSum _ fun v _ => h2 u v
    rw [mean_sum _ h3]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mean_sum _ (h2 u)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_const_mul, triple, table_eq]
  let a (σ : SpinConfiguration N) (k : Fin N) := weightedSpin S f σ k
  let b (σ : SpinConfiguration N) (k : Fin N) := weightedSpin {x} (fun _ => 1) σ k
  have h2 (σ : SpinConfiguration N) :
      ∑ u ∈ S, ∑ v ∈ S, f u * f v * (labels i j {x,x} {u,v} σ).re =
        ((a σ i ^ 2 * b σ i ^ 2 + a σ j ^ 2 * b σ j ^ 2) + 4 * (a σ i * a σ j * (b σ i * b σ j))) +
          -(a σ i ^ 2 * b σ j ^ 2 + a σ j ^ 2 * b σ i ^ 2) := by
    have hp (k l : Fin N) : ∑ u ∈ S, ∑ v ∈ S, f u * f v * ((σ u).val k * (σ v).val l) =
        a σ k * a σ l := by
      simp only [a, weightedSpin_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hq : ∑ u ∈ S, ∑ v ∈ S, f u * f v * (labels i j {x,x} {u,v} σ).re =
        (b σ i ^ 2 - b σ j ^ 2) *
          (∑ u ∈ S, ∑ v ∈ S, f u * f v * ((σ u).val i * (σ v).val i) -
            ∑ u ∈ S, ∑ v ∈ S, f u * f v * ((σ u).val j * (σ v).val j)) +
        2 * (b σ i * b σ j) * (∑ u ∈ S, ∑ v ∈ S, f u * f v * ((σ u).val i * (σ v).val j) +
            ∑ u ∈ S, ∑ v ∈ S, f u * f v * ((σ u).val j * (σ v).val i)) := by
      simp only [b, single_apply, label_re, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hq, hp, hp, hp, hp]
    ring
  have ha (k : Fin N) := continuous_weightedSpin_apply N S f k
  have hb (k : Fin N) := continuous_weightedSpin_apply N {x} (fun _ => 1) k
  have hm := cont_mixed (N := N) S f {x} (fun _ => 1)
  have c1 : Continuous fun σ => a σ i ^ 2 * b σ i ^ 2 + a σ j ^ 2 * b σ j ^ 2 :=
    (hm i i).add (hm j j)
  have c2 : Continuous fun σ => 4 * (a σ i * a σ j * (b σ i * b σ j)) :=
    continuous_const.mul (((ha i).mul (ha j)).mul ((hb i).mul (hb j)))
  have c3 : Continuous fun σ => a σ i ^ 2 * b σ j ^ 2 + a σ j ^ 2 * b σ i ^ 2 :=
    (hm i j).add (hm j i)
  have c12 : Continuous fun σ => (a σ i ^ 2 * b σ i ^ 2 + a σ j ^ 2 * b σ j ^ 2) +
      4 * (a σ i * a σ j * (b σ i * b σ j)) := c1.add c2
  have c3' : Continuous fun σ => -(a σ i ^ 2 * b σ j ^ 2 + a σ j ^ 2 * b σ i ^ 2) := c3.neg
  have h3 := mixed_turn (S := S) (f := f) (T := {x}) (g := fun _ => 1) h hij
  rw [h1]
  simp only [h2]
  rw [mean_add c12 c3', mean_add c1 c2, integral_neg, integral_const_mul,
    mean_add (hm i i) (hm j j), mean_add (hm i j) (hm j i)]
  change (mixed ν S f {x} (fun _ => 1) i i + mixed ν S f {x} (fun _ => 1) j j + 4 * _) +
    -(mixed ν S f {x} (fun _ => 1) i j + mixed ν S f {x} (fun _ => 1) j i) = _
  rw [mixed_diag h j i, mixed_off h hij hij.symm]
  linarith

theorem link_plane_amp (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    link ν.toMeasure (plane S f i j) (amp i j x) =
      (N - 2) / (2 * N) * ∑ u ∈ S, ∑ v ∈ S, f u * f v * triple i j ν x u v := by
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  rw [amp_others hij, link_add_const ν (continuous_plane S f i j) (continuous_others _ _ i j),
    link_plane_others h hij, single_mean h, triple_weighted h hij, ← mixed_single (x := x) h hij]
  field_simp
  ring

theorem link_others_amp (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    link ν.toMeasure (others S f i j) (amp i j x) =
      (N - 2) / (2 * N) * ∑ u ∈ S, ∑ v ∈ S, f u * f v * triple i j ν x u v := by
  have hs : mixed ν {x} (fun _ => 1) S f i j = mixed ν S f {x} (fun _ => 1) i j := by
    rw [← mixed_off (k := j) (l := i) h hij hij.symm]
    exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  rw [← link_plane_amp h hij, amp_others hij,
    link_add_const ν (continuous_plane S f i j) (continuous_others _ _ i j),
    ← amp_others hij, amp_plane,
    link_add_const ν (continuous_others S f i j) (continuous_plane _ _ i j), link_comm,
    link_plane_others h hij, link_plane_others h hij, hs, mul_comm (∫ _, _ ∂ν.toMeasure)]

/-- The covariance of two amplitudes is the two-point function of the second charge. -/
theorem link_amp (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x y : Site) :
    link ν.toMeasure (amp i j x) (amp i j y) = (N - 2) / (2 * N) * charge i j 2 ν (y - x) := by
  have hs := spinSymmetric_of_isotropic h.isotropic
  rw [link_comm, amp_plane i j x, link_add_const ν (by
      rw [amp_plane]
      exact (continuous_plane _ _ i j).add continuous_const) (continuous_plane _ _ i j), link_comm,
    link_plane_amp hs hij, Finset.sum_singleton, Finset.sum_singleton, one_mul, one_mul]
  have := Growth.table_double (i := i) (j := j) h.stationary y x
  rw [triple, this, show x - y = -(y - x) by abel, Growth.charge_neg h.stationary]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
