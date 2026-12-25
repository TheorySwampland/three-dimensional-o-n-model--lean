module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Ratio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Size

/-! Bounds with the exact power of the distance for the words with residues. The constants
do not depend on the distance, because every table is read in the units of its own radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (table triple)
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p q q' : Space} {r ε : ℝ} {L : ℕ}

theorem corner_dist (h : p ≠ q) :
    ∀ᶠ R : ℕ in atTop, ‖p - q‖ / 4 * R ≤ dist (corner R p) (corner R q) := by
  have hd : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / ‖p - q‖),
    eventually_gt_atTop 0] with R h1 hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h2 := norm_point_sub hR (corner R p) (corner R q)
  have h3 := norm_corner_le hR p
  have h4 := norm_corner_le hR q
  have h5 : ‖p - q‖ ≤ ‖point R (corner R p) - p‖ + ‖point R (corner R p) - point R (corner R q)‖ +
      ‖point R (corner R q) - q‖ := by
    calc ‖p - q‖ = ‖-(point R (corner R p) - p) + (point R (corner R p) - point R (corner R q)) +
          (point R (corner R q) - q)‖ := by congr 1; abel
      _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg])
  have h6 : (2:ℝ) / R + 2 / R ≤ ‖p - q‖ / 2 := by
    rw [← add_div,div_le_iff₀ hR']
    rw [div_le_iff₀ hd] at h1
    linarith
  nlinarith

/-- Two double and two ordinary labels at mutual distance `t * R`. -/
theorem pair_uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ᶠ R : ℕ in atTop, ∀ a b x y : Site,
      t * R ≤ dist a b → t * R ≤ dist a x → t * R ≤ dist a y → t * R ≤ dist b x →
        t * R ≤ dist b y → t * R ≤ dist x y →
          mean i j ν R [.site false a,.site true b,.pole true x,.pole false y] ≤ C / t ^ 3 := by
  obtain ⟨C,hC,h1⟩ := size h hij hf hr (by norm_num : (1:ℝ) < 5/4) 4
  obtain ⟨K,hK,h2⟩ := double_ratio h hij hf hr hn he hp
  refine ⟨C * (2 * K) ^ 2 * 3,by positivity,fun t ht => ?_⟩
  have hl : Tendsto (fun R : ℕ => ⌊t * R⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  filter_upwards [hl.eventually (h1 (fun _ => 1) fun _ => one_pos),h2 (t / 2) (by positivity),
    axial_ratio h hij hf ht,tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / t)]
    with R h3 h4 h5 h6 a b x y hab hax hay hbx hby hxy
  rw [div_le_iff₀ ht] at h6
  have h7 : (⌊t * R⌋₊ : ℝ) ≤ t * R := Nat.floor_le (by positivity)
  have h8 := Nat.lt_floor_add_one (t * R)
  have h9 : t / 2 * R ≤ ⌊t * R⌋₊ := by linarith
  set S := ⌊t * R⌋₊
  have hX : ∀ k l : Fin 4, k ≠ l → t * R ≤ dist (![a,b,x,y] k) (![a,b,x,y] l) := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> first
      | exact absurd rfl hkl
      | exact hab
      | exact hax
      | exact hay
      | exact hbx
      | exact hby
      | exact hxy
      | exact hab.trans_eq (dist_comm _ _)
      | exact hax.trans_eq (dist_comm _ _)
      | exact hay.trans_eq (dist_comm _ _)
      | exact hbx.trans_eq (dist_comm _ _)
      | exact hby.trans_eq (dist_comm _ _)
      | exact hxy.trans_eq (dist_comm _ _)
  have hA : ∀ k : Fin 4, ((![.site false a,.site true b,.pole true x,.pole false y] :
      Fin 4 → Atom) k).region = {![a,b,x,y] k} := by
    have hr1 (s : Bool) (x : Site) : (Atom.site s x).region = {x} := by
      simp [Atom.site,Atom.region,Finsupp.support_single]
    intro k
    fin_cases k
    · exact hr1 _ _
    · exact hr1 _ _
    · rfl
    · rfl
  have h10 := h3 ![.site false a,.site true b,.pole true x,.pole false y] (by
    intro k l hkl u hu v hv
    rw [hA,Finset.mem_singleton] at hu hv
    rw [one_mul,hu,hv]
    exact h7.trans (hX k l hkl))
  have h11 : List.ofFn ![Atom.site false a,.site true b,.pole true x,.pole false y] =
      [.site false a,.site true b,.pole true x,.pole false y] := by simp [List.ofFn_succ]
  have h12 (b : Bool) : rate (5/4) b 1 = 1 := by cases b <;> simp [rate]
  rw [h11] at h10
  simp only [Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,h12,
    Atom.site,Atom.weight,mul_one,Finsupp.sum_single_index,abs_zero,abs_one] at h10
  have h13 := (le_abs_self _).trans h10
  change mean i j ν S [.site false a,.site true b,.pole true x,.pole false y] ≤ C at h13
  have hb := Growth.double_pos h hij
  have hg := Growth.axial_pos h hij
  rw [mean_pair h hij,div_le_iff₀ (mul_pos (pow_pos (hb _) 2) (hg _))] at h13 ⊢
  have h14 : double i j ν S ≤ 2 * K / t * double i j ν R := (h4 S h9).trans_eq (by field_simp)
  calc _ ≤ C * (double i j ν S ^ 2 * axial i j ν S) := h13
    _ ≤ C * ((2 * K / t * double i j ν R) ^ 2 * (3 / t * axial i j ν R)) := by
        gcongr
        · exact (hg _).le
        · exact (hb _).le
        · exact (h5 S h9 h7).1
    _ = _ := by field_simp

theorem bare_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (p q : Space) :
    0 ≤ bare i j ν R p q := by
  have e : bare i j ν R p q = _ := mean_bare R _ _
  rw [e]
  exact div_nonneg (Growth.Chain.table_nonneg hij h _ _) (sq_nonneg _)

theorem bare_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : Space, p ≠ q → ∀ᶠ R : ℕ in atTop,
      bare i j ν R p q ≤ C / ‖p - q‖ ^ 2 := by
  obtain ⟨K,hK,h2⟩ := double_ratio h hij hf hr hn he hp
  refine ⟨(4 * K) ^ 2,by positivity,fun p q hpq => ?_⟩
  have hd : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  filter_upwards [corner_dist hpq,h2 (‖p - q‖ / 4) (by positivity)] with R h3 h4
  have e : bare i j ν R p q = _ := mean_bare R _ _
  have hb := Growth.double_pos h hij
  have h5 := h4 (radius (corner R q - corner R p)) (by
    rw [radius_sub,dist_comm]
    exact h3)
  rw [e,div_le_iff₀ (pow_pos (hb R) 2),Growth.table_double h.stationary]
  refine (Growth.charge_le_axis h hij two_ne_zero _).trans ?_
  rw [← Growth.double_sq h hij]
  refine (pow_le_pow_left₀ (hb _).le h5 2).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
