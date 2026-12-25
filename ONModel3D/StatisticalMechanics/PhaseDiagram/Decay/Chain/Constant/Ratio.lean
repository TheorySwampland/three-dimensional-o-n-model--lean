module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Limit

/-! The amplitude of the double labels grows at most like the inverse scale, with a constant
which does not depend on the scale, item 6 of the survey. The coefficient is read at two
radii with an integral ratio, where the windows agree exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A window at the radius `m * R` and a smaller scale is the window at the radius `R`. -/
private theorem well_value (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {m R : ℕ} (hm : 1 ≤ m)
    (hR : 1 ≤ R) {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < 1) (s : Bool) (σ : SpinConfiguration N) :
    ((Piece.well s 1 (ε / m) 0).atom (m * R)).value i j ν (m * R) σ =
      (((m:ℝ)⁻¹ * (√(axial i j ν R) / √(axial i j ν (m * R))) : ℝ) : ℂ) *
        ((Piece.well s 1 ε 0).atom R).value i j ν R σ := by
  have p := Growth.profile h hij
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 : √(axial i j ν R) ≠ 0 := (Real.sqrt_pos.mpr (p.pos _)).ne'
  have h2 : √(axial i j ν (m * R)) ≠ 0 := (Real.sqrt_pos.mpr (p.pos _)).ne'
  have h3 (x : Site) : (m:ℝ) • point (m * R) x = point R x := by
    ext l
    simp only [PiLp.smul_apply,Tensor.point_apply,smul_eq_mul]
    push_cast
    field_simp
  have h4 (x : Site) : well (ε / m) (point (m * R) x - 0) = m ^ 2 * well ε (point R x - 0) := by
    rw [well_scale (ε / m),well_scale ε,sub_zero,sub_zero,← h3 x,smul_smul,inv_div,inv_mul_eq_div]
    field_simp
  rw [Piece.well,Piece.well,wave_value,wave_value,Finset.mul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun x hx => ?_) (fun x hx => ?_) fun x _ => ?_
  · rw [Pressure.box_mem_iff] at hx ⊢
    intro l
    have h5 := hx l
    have h6 : 1 * R ≤ 1 * (m * R) := by nlinarith
    have h7 : ((1 * R : ℕ) : ℤ) ≤ ((1 * (m * R) : ℕ) : ℤ) := by exact_mod_cast h6
    exact ⟨by linarith [h5.1],by linarith [h5.2]⟩
  · have h5 := (Finset.mem_sdiff.mp hx).2
    have h6 : well ε (point R x - 0) = 0 := by
      by_contra h7
      refine h5 ?_
      have h8 : ‖point R x - 0‖ ≤ 3 / 2 * ε := by
        by_contra h9
        exact h7 (well_eq_zero hε (.inr (not_le.mp h9)))
      rw [sub_zero] at h8
      rw [Pressure.box_mem_iff]
      intro l
      have h9 := (Tensor.abs_apply_le (point R x) l).trans h8
      rw [Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR'] at h9
      have h10 : |(x l : ℝ)| ≤ ((1 * R : ℕ) : ℝ) := by
        push_cast
        nlinarith
      rw [abs_le] at h10
      exact ⟨by exact_mod_cast h10.1,by exact_mod_cast h10.2⟩
    simp only [h4,h6,mul_zero,zero_div,Complex.ofReal_zero,zero_mul]
  · simp only [h4]
    have h5 : ((√(axial i j ν R) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
    have h6 : ((√(axial i j ν (m * R)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
    have h7 : (m : ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
    have h8 : (R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
    push_cast
    field_simp

/-- The coefficient at two radii. -/
private theorem read_ratio (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {m R : ℕ} (hm : 1 ≤ m)
    (hR : 1 ≤ R) : read i j ν
      [.well true 1 (4 * (1 / 16 / m)) 0,.well true 1 (1 / 16 / m) 0,.pole false 0] (m * R) =
        (m:ℝ)⁻¹ ^ 2 * (axial i j ν R / axial i j ν (m * R)) *
          (double i j ν R / double i j ν (m * R)) * (2 * coefficient i j ν R) := by
  have p := Growth.profile h hij
  have h1 : 2 * coefficient i j ν R =
      read i j ν [.well true 1 (1/4) 0,.well true 1 (1/16) 0,.pole false 0] R := by
    rw [coefficient,mul_div_cancel₀ _ two_ne_zero]
    exact read_perm (List.Perm.swap _ _ _)
  have h2 (σ : SpinConfiguration N) : value i j ν (m * R)
      ([Piece.well true 1 (4 * (1 / 16 / m)) 0,.well true 1 (1 / 16 / m) 0,.pole false 0].map
        (Piece.atom (m * R))) σ = (((m:ℝ)⁻¹ ^ 2 * (axial i j ν R / axial i j ν (m * R)) *
          (double i j ν R / double i j ν (m * R)) : ℝ) : ℂ) * value i j ν R
            ([Piece.well true 1 (1/4) 0,.well true 1 (1/16) 0,.pole false 0].map (Piece.atom R)) σ := by
    have h3 : (4:ℝ) * (1 / 16 / m) = 1 / 4 / m := by ring
    have h4 : (Piece.pole false 0).atom (m * R) = (Piece.pole false 0).atom R := by
      simp only [Piece.atom,corner_zero]
    have h5 : ((Piece.pole false 0).atom R).value i j ν (m * R) σ =
        ((double i j ν R / double i j ν (m * R) : ℝ) : ℂ) *
          ((Piece.pole false 0).atom R).value i j ν R σ := by
      have h6 : ((double i j ν R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (p.double_pos R).ne'
      simp only [Piece.atom,Atom.value]
      push_cast
      field_simp
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,h3,h4,h5]
    rw [well_value h hij hm hR (by norm_num) (by norm_num),
      well_value h hij hm hR (by norm_num) (by norm_num)]
    have h7 : axial i j ν R / axial i j ν (m * R) =
        (√(axial i j ν R) / √(axial i j ν (m * R))) ^ 2 := by
      rw [div_pow,Real.sq_sqrt (p.pos _).le,Real.sq_sqrt (p.pos _).le]
    rw [h7]
    push_cast
    ring
  rw [h1,read,read,mean,mean]
  simp only [h2]
  rw [integral_const_mul,Complex.re_ofReal_mul]

/-- The amplitude at a fixed fraction of a radius. -/
private theorem double_fraction (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : IsFree i j ν) (hn : Null i j ν) (hp : Positive i j ν) : ∃ K : ℝ, 0 < K ∧
      ∀ m : ℕ, 1 ≤ m → ∀ᶠ R : ℕ in atTop, double i j ν R ≤ K * m * double i j ν (m * R) := by
  have p := Growth.profile h hij
  obtain ⟨a,b,ha,hab⟩ := hp
  have hb : 0 < b := by
    obtain ⟨R,h1,h2⟩ := hab.exists
    linarith
  refine ⟨(2 * b + 1) / a,by positivity,fun m hm => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht : Tendsto (fun R : ℕ => m * R) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega)
  have h1 := (coefficient_scale hn (δ := 1 / 16 / m) (by positivity)
    (div_le_self (by norm_num) hm1) (L := 1) le_rfl).comp ht
  filter_upwards [hab,ht.eventually hab,(Metric.tendsto_nhds.mp h1) 1 one_pos,
    hf.newton (m / 2) (2 * m) (m:ℝ)⁻¹ (by positivity) (by positivity),eventually_ge_atTop 1]
    with R h2 h3 h4 h5 hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h6 : ‖point R (axis (m * R))‖ = m := by
    have h7 : point R (axis (m * R)) = EuclideanSpace.single 0 (m:ℝ) := by
      ext l
      rw [Tensor.point_apply,axis]
      by_cases hl : l = 0
      · subst hl
        simp [hR'.ne']
      · simp [hl]
    rw [h7,PiLp.norm_single,Real.norm_of_nonneg (by positivity)]
  have h7 := (abs_le.mp (h5 (axis (m * R)) (by rw [h6]; linarith) (by rw [h6]; linarith))).2
  rw [h6] at h7
  have h8 : axial i j ν (m * R) / axial i j ν R ≤ 2 * (m:ℝ)⁻¹ := by
    have : axial i j ν (m * R) = charge i j 1 ν (axis (m * R)) := rfl
    rw [this]
    linarith
  have hg := p.pos R
  have hg' := p.pos (m * R)
  have h9 : (m:ℝ) / 2 ≤ axial i j ν R / axial i j ν (m * R) := by
    rw [div_le_iff₀ hg] at h8
    rw [le_div_iff₀ hg']
    have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : (0:ℝ) ≤ m / 2)
    refine h10.trans_eq ?_
    field_simp
  rw [Function.comp_apply,dist_zero_right,Real.norm_eq_abs,read_ratio h hij hm hR] at h4
  set q := double i j ν R / double i j ν (m * R) with hq
  have hq0 : 0 < q := div_pos (p.double_pos _) (p.double_pos _)
  have h10 := (abs_lt.mp h4).2
  have h11 : (m:ℝ)⁻¹ ^ 2 * (m / 2) * q * (2 * a) ≤ 2 * b + 1 := by
    have h12 : (m:ℝ)⁻¹ ^ 2 * (m / 2) * q * (2 * a) ≤
        (m:ℝ)⁻¹ ^ 2 * (axial i j ν R / axial i j ν (m * R)) * q * (2 * coefficient i j ν R) := by
      gcongr
      exact h2.1
    linarith [h3.2]
  have h12 : (m:ℝ)⁻¹ ^ 2 * (m / 2) * q * (2 * a) = q * a / m := by field_simp
  rw [h12,div_le_iff₀ hm',← le_div_iff₀ ha] at h11
  rw [hq,div_le_iff₀ (p.double_pos _)] at h11
  refine h11.trans_eq ?_
  ring

/-- The amplitude at the scale `t`, with the exponent one. -/
theorem double_ratio (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hp : Positive i j ν) : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      0 < t → t ≤ 1 → ∀ᶠ R : ℕ in atTop, double i j ν ⌊t * R⌋₊ ≤ K * t⁻¹ * double i j ν R := by
  have p := Growth.profile h hij
  obtain ⟨K,hK,h1⟩ := double_fraction h hij hf hn hp
  obtain ⟨C,R₀,h2⟩ := hr 2 (by norm_num)
  refine ⟨K * 3 * (max C 1 * 4),by positivity,fun t ht ht1 => ?_⟩
  let m := ⌈2 / t⌉₊
  have hm : 2 / t ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 3 / t := by
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / t)
    have h4 : 1 ≤ 1 / t := by rwa [le_div_iff₀ ht,one_mul]
    have h5 : 3 / t = 2 / t + 1 / t := by ring
    linarith
  have hm0 : (0:ℝ) < m := (by positivity : 0 < 2 / t).trans_le hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  filter_upwards [(Nat.tendsto_div_const_atTop (by omega : m ≠ 0)).eventually (h1 m hm1),
    eventually_ge_atTop (max R₀ (2 * m))] with R h3 hR
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 2 * m ≤ R := (le_max_right _ _).trans hR
  have hdiv := Nat.div_add_mod R m
  have hmod := Nat.mod_lt R (by omega : 0 < m)
  have h4 : 1 ≤ m * (R / m) := by
    have : 1 ≤ R / m := (Nat.one_le_div_iff (by omega)).mpr (by omega)
    nlinarith
  have h5 : R ≤ 2 * (m * (R / m)) := by omega
  have h6 : R / m ≤ ⌊t * R⌋₊ := by
    refine Nat.le_floor ?_
    have h7 : ((R / m : ℕ) : ℝ) ≤ R / m := Nat.cast_div_le
    refine h7.trans ?_
    rw [div_le_iff₀ hm0]
    rw [div_le_iff₀ ht] at hm
    nlinarith [(Nat.cast_nonneg R : (0:ℝ) ≤ R)]
  have h7 := h2 R hR0 (m * (R / m)) h4 (Nat.mul_div_le R m)
  have h8 : ((R:ℝ) / (m * (R / m) : ℕ)) ^ (2:ℝ) ≤ 4 := by
    have h9 : (0:ℝ) < (m * (R / m) : ℕ) := by exact_mod_cast h4
    have h10 : (R:ℝ) / (m * (R / m) : ℕ) ≤ 2 := by
      rw [div_le_iff₀ h9]
      exact_mod_cast h5
    refine (Real.rpow_le_rpow (by positivity) h10 (by norm_num)).trans_eq ?_
    norm_num
  have hb := p.double_pos R
  calc double i j ν ⌊t * R⌋₊ ≤ double i j ν (R / m) := p.double_anti h6
    _ ≤ K * m * double i j ν (m * (R / m)) := h3
    _ ≤ K * (3 / t) * (max C 1 * 4 * double i j ν R) := by
        refine mul_le_mul (by gcongr) (h7.trans ?_) (p.double_pos _).le (by positivity)
        have h11 : (0:ℝ) ≤ ((R:ℝ) / (m * (R / m) : ℕ)) ^ (2:ℝ) := by positivity
        have h12 : C * ((R:ℝ) / (m * (R / m) : ℕ)) ^ (2:ℝ) ≤ max C 1 * 4 :=
          mul_le_mul (le_max_left _ _) h8 h11 (by positivity)
        gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
