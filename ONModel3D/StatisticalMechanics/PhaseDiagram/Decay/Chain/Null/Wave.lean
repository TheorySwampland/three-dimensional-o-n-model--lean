module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Word
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Fact
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Window

/-! A window of ordinary labels in a slab whose Newton potential is negligible beyond a plane
on a second axis has a negligible mean with every word outside the slab, items 3 and 4 of the
survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (labels table)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {s : Bool} {v : Site →₀ ℝ} {W : List Atom}

/-- The Newton potential of a window on the lattice. -/
def potential (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (v : Site →₀ ℝ)
    (z : Site) : ℝ := v.sum fun x r => r * charge i j 1 ν (z - x)

/-- The reflected square of a window of ordinary labels. -/
theorem echo_wave (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (s : Bool) (v : Site →₀ ℝ)
    (R : ℕ) (n : Normal) (k : ℤ) : echo ν n k (value i j ν R [.wave s v]) =
      (v.sum fun y r => r * potential i j ν v (n.mirror k y)) / axial i j ν R := by
  have ha := (Growth.profile h hij).pos R
  have h1 (z w : ℂ) : (signed s z / (Real.sqrt (axial i j ν R) : ℂ) *
      conj (signed s w / (Real.sqrt (axial i j ν R) : ℂ))).re =
        (((axial i j ν R)⁻¹ : ℝ) * (z * conj w)).re := by
    have h2 : (Real.sqrt (axial i j ν R) : ℂ) * Real.sqrt (axial i j ν R) = axial i j ν R := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt ha.le]
    have h3 : signed s z / (Real.sqrt (axial i j ν R) : ℂ) *
        conj (signed s w / (Real.sqrt (axial i j ν R) : ℂ)) =
          ((axial i j ν R)⁻¹ : ℝ) * (signed s z * conj (signed s w)) := by
      rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,h2,Complex.ofReal_inv,div_eq_inv_mul]
    rw [h3,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    congr 1
    cases s
    · simp only [signed,Bool.false_eq_true,ite_false,Complex.conj_conj,Complex.mul_re,
        Complex.conj_re,Complex.conj_im]
      ring
    · simp only [signed,ite_true]
  have h2 := Tensor.integral_expand (ν := ν) (i := i) (j := j) (v.support ×ˢ v.support)
    (fun p => (axial i j ν R)⁻¹ * (v p.1 * v p.2)) (fun p => {p.1})
    (fun p => {n.mirror k p.2}) (F := fun σ => ((axial i j ν R)⁻¹ : ℝ) *
      ((v.sum fun x a => (a:ℂ) * coord i j (σ x)) *
        conj (v.sum fun x a => (a:ℂ) * coord i j (σ (n.mirror k x))))) fun σ => by
    simp only [Finsupp.sum,map_sum,map_mul,Complex.conj_ofReal]
    rw [Finset.sum_mul_sum,Finset.sum_product,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [labels,Multiset.map_singleton,Multiset.prod_singleton]
    push_cast
    ring
  simp only [echo,value,List.map_cons,List.map_nil,List.prod_singleton,Atom.value,h1]
  refine h2.trans ?_
  rw [Finset.sum_product_right,div_eq_inv_mul,Finsupp.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [potential,Finsupp.sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Growth.table_pair h.stationary]
  ring

theorem combination_single (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (W : List Atom) : combination i j ν R [(1,W)] = value i j ν R W := by
  funext σ
  simp [combination]

/-- Windows `v R` in the slab `|x a - c * R| ≤ δ * R` and below the height `d * R` on the
axis `b`, whose potential is negligible above `(d + δ) * R`. -/
theorem wave_quiet (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hs : SlabWord i j ν)
    {v : ℕ → Site →₀ ℝ} {a b : Fin 3} (hab : a ≠ b) {c d δ D B : ℝ} (hδ : 0 < δ)
    (hv : ∀ᶠ R : ℕ in atTop, ((v R).sum fun _ r => |r|) ≤ B ∧ ∀ x ∈ (v R).support,
      ‖x‖ ≤ D * R ∧ |x a - c * R| ≤ δ * R ∧ (x b : ℝ) ≤ d * R)
    (hp : ∀ Λ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ z : Site, ‖z‖ ≤ Λ * R →
      (d + δ) * R ≤ z b → |potential i j ν (v R) z| ≤ ε * axial i j ν R)
    (n : ℕ) {κ Λ C η : ℝ} (hκ : 0 < κ) (hκδ : κ ≤ δ) (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ (s : Bool) (W : List Atom), W.length ≤ n → Spread κ Λ C R W →
      (∀ e ∈ W, ∀ x ∈ e.region, 2 * δ * R ≤ |x a - c * R|) →
        |mean i j ν R (.wave s (v R) :: W)| ≤ η := by
  let L := |D| + |Λ| + |c| + |d| + δ + 1
  let C' := max 1 (max C B)
  obtain ⟨ζ,R₀,hζ,h1⟩ := hs (n + 1) δ κ L C' η hκ hκδ hη
  have hB : 0 < |B| + 1 := by positivity
  filter_upwards [hv,hp (5 * L) (ζ / (|B| + 1)) (by positivity),eventually_ge_atTop R₀,
    eventually_ge_atTop 1] with R hv hp hR hR1 s W hn hS hW
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hR0 : (0:ℝ) ≤ R := by linarith
  have ha := (Growth.profile h hij).pos R
  have hDL : D ≤ L := by
    simp only [L]
    linarith [le_abs_self D,abs_nonneg Λ,abs_nonneg c,abs_nonneg d]
  have hΛL : Λ ≤ L := by
    simp only [L]
    linarith [le_abs_self Λ,abs_nonneg D,abs_nonneg c,abs_nonneg d]
  let k : ℤ := ⌈(2 * d + δ) * R⌉
  have hk1 : (2 * d + δ) * R ≤ k := Int.le_ceil _
  have hk2 : (k:ℝ) < (2 * d + δ) * R + 1 := Int.ceil_lt_add_one _
  have hk : |(k:ℝ)| ≤ 2 * L * R := by
    have h2 : |(2 * d + δ) * R| ≤ (2 * |d| + δ) * R := by
      rw [abs_mul,Nat.abs_cast]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_two,abs_of_pos hδ]
    have h3 : (2 * |d| + δ) * R + 1 ≤ 2 * L * R := by
      have h4 : 0 ≤ (|D| + |Λ| + |c|) * R := by positivity
      have h5 : 0 ≤ δ * R := by positivity
      simp only [L]
      nlinarith
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1,h2.2]
  have hO : combination i j ν R [(1,[.wave s (v R)])] = value i j ν R [.wave s (v R)] :=
    combination_single i j ν R _
  have h2 := h1 R hR [(1,[.wave s (v R)])] W a b c k hab (by simp) (fun t ht => ?_) ?_
    (hn.trans (Nat.le_succ n)) ⟨fun e he => ⟨(hS.bounded e he).1.trans
      ((le_max_left _ _).trans (le_max_right _ _)),fun x hx => ((hS.bounded e he).2 x hx).trans
        (mul_le_mul_of_nonneg_right hΛL hR0)⟩,hS.apart⟩ hW hk (.inl ?_) ?_
  · rw [hO] at h2
    refine le_trans (le_of_eq ?_) h2
    have h3 (σ : SpinConfiguration N) : value i j ν R (.wave s (v R) :: W) σ =
        value i j ν R [.wave s (v R)] σ * value i j ν R W σ := by simp [value]
    simp only [mean,h3]
  · rw [List.mem_singleton.mp ht]
    refine ⟨(abs_one (α := ℝ)).trans_le (le_max_left _ _),by simp,⟨fun e he => ?_,by simp⟩,fun e he x hx => ?_⟩
    · rw [List.mem_singleton.mp he]
      exact ⟨hv.1.trans ((le_max_right _ _).trans (le_max_right _ _)),fun x hx =>
        (hv.2 x hx).1.trans (mul_le_mul_of_nonneg_right hDL hR0)⟩
    · rw [List.mem_singleton.mp he] at hx
      exact (hv.2 x hx).2.1
  · simp only [L]
    linarith [abs_nonneg D,abs_nonneg Λ,abs_nonneg d]
  · intro t ht e he x hx
    rw [List.mem_singleton.mp ht] at he
    rw [List.mem_singleton.mp he] at hx
    have h3 := (hv.2 x hx).2.2
    have h4 : 0 ≤ δ * R := by positivity
    have h5 : (2:ℝ) * x b ≤ k := by linarith
    exact_mod_cast h5
  · rw [hO,echo_wave h hij,div_le_iff₀ ha]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    have h3 (y : Site) (hy : y ∈ (v R).support) :
        |v R y * potential i j ν (v R) ((Normal.axis b).mirror k y)| ≤
          |v R y| * (ζ / (|B| + 1) * axial i j ν R) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (hp _ ?_ ?_) (abs_nonneg _)
      · refine (norm_mirror_le _ k y).trans ?_
        have h4 := (hv.2 y hy).1.trans (mul_le_mul_of_nonneg_right hDL hR0)
        linarith
      · have h4 := (hv.2 y hy).2.2
        rw [Normal.axis_mirror]
        simp only [QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
        push_cast
        linarith
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    refine (mul_le_mul_of_nonneg_right (hv.1.trans (le_abs_self B)) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hB]
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
