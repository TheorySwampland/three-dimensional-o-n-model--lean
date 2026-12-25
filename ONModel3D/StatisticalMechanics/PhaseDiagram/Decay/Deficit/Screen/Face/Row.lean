module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Posterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Row

/-! The amplitudes of a slab as signals: they are bounded and positively correlated after
every positive one-site tilt, and at a record the row sums of their covariance over a thin
layer gain a power of the thickness, discovery/tilt/thin.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Report
open Growth
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem continuous_amp (i j : Fin N) (x : Site) : Continuous (amp i j x) := by
  rw [Source.amp_plane]
  exact (Source.continuous_plane _ _ i j).add continuous_const

theorem signal_bounded (h : Setting β ν i j) (S : Finset Site) :
    Report.Signal (signal i j S) := by
  refine ⟨fun x => (continuous_amp i j x.val).measurable, fun x σ => ?_⟩
  have hN₃ : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have h1 : (σ x.val).val i ^ 2 + (σ x.val).val j ^ 2 ≤ 1 := by
    refine le_of_le_of_eq ?_ (Source.square_sum (σ x.val))
    rw [← Finset.sum_pair (f := fun k => (σ x.val).val k ^ 2) h.ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 : (2:ℝ) / N ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h3 : (0:ℝ) ≤ 2 / N := by positivity
  rw [signal, amp, abs_le]
  constructor <;> nlinarith [sq_nonneg ((σ x.val).val i), sq_nonneg ((σ x.val).val j)]

open scoped Classical in
theorem correlated_signal (h : Setting β ν i j) (S : Finset Site) (x y : ↥S) :
    Report.Correlated (signal i j S) ν.toMeasure (signal i j S x) (signal i j S y) := by
  intro A w hw hp
  let w' (z : Site) : ℝ → ℝ := if hz : z ∈ S then w ⟨z, hz⟩ else fun _ => 1
  have h1 := (((Source.blocks_positive h ∅ (f := fun _ => 0) (fun _ => le_rfl)
    (A.map (Function.Embedding.subtype _)) (w := w') (fun z => ?_) fun z u hu => ?_).2 x.val).2.2)
      y.val
  · have h2 : (fun σ : SpinConfiguration N =>
        ∏ z ∈ A.map (Function.Embedding.subtype _), w' z (amp i j z σ)) =
          fun σ => ∏ z ∈ A, w z (signal i j S z σ) := by
      funext σ
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun z _ => by simp [w', signal]
    rw [h2] at h1
    exact h1
  · by_cases hz : z ∈ S
    · simpa [w', hz] using hw _
    · simpa [w', hz] using continuous_const
  · by_cases hz : z ∈ S
    · simpa [w', hz] using hp _ u hu
    · simp [w', hz]

/-- The covariance of two signals is nonnegative at every time of a protocol. -/
theorem signal_cov_nonneg (h : Setting β ν i j) {S : Finset Site} {K : ℕ}
    (P : Protocol ↥S K) (k : ℕ) (x y : ↥S) (ξ : Record K) :
    0 ≤ P.cov (signal i j S) ν.toMeasure k (signal i j S x) (signal i j S y) ξ := by
  have hq := (signal_bounded h S).regular ν.toMeasure
  exact (correlated_signal h S x y).cov_nonneg hq (hq.integrable x) (hq.integrable y)
    (hq.integrable_mul y (hq.integrable x)) P k ξ

/-- The second charge around a site of the box at a record. -/
theorem charge_record (h : Setting β ν i j) {η : ℝ} (hη : 0 < η) (C₀ : ℝ) :
    ∃ A > 0, Late i j ν η C₀ fun R => 1 ≤ R ∧
      charge i j 2 ν 0 ≤ A * double i j ν R ^ 2 * ((2 * R : ℕ) : ℝ) ^ (2 + 2 * η) ∧
        ∀ z : Site, 1 ≤ radius z → radius z ≤ 2 * R → charge i j 2 ν z ≤
          A * double i j ν R ^ 2 * (((2 * R : ℕ) : ℝ) / radius z) ^ (2 + 2 * η) := by
  have p := profile h.state h.ne
  obtain ⟨C, R₀, hR₀, hrec'⟩ := Source.record_multiple (ρ := 1 + η) h.state h.ne (by linarith) C₀
    (M := 2) (by norm_num)
  have hb₀ := p.double_pos 0
  have hb₁ := p.double_pos 1
  set D := 1 + double i j ν 0 ^ 2 / double i j ν 1 ^ 2
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hx (z : Site) : charge i j 2 ν z ≤ double i j ν (radius z) ^ 2 := by
    rw [double_sq h.state h.ne]
    exact charge_le_axis h.state h.ne two_ne_zero z
  refine ⟨D * (C ^ 2 + 1), by positivity, R₀, fun R hR hrec => ?_⟩
  have hR₁ := hR₀.trans hR
  have hs (r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ 2 * R) : double i j ν r ^ 2 ≤
      (C ^ 2 + 1) * double i j ν R ^ 2 * (((2 * R : ℕ) : ℝ) / r) ^ (2 + 2 * η) := by
    have h1 := pow_le_pow_left₀ (p.double_pos r).le (hrec' R hR hrec r hr hrR) 2
    have h2 : ((((2 * R : ℕ) : ℝ) / r) ^ (1 + η)) ^ 2 =
        (((2 * R : ℕ) : ℝ) / r) ^ (2 + 2 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, h2] at h1
    have h3 : double i j ν (2 * R) ^ 2 ≤ double i j ν R ^ 2 :=
      pow_le_pow_left₀ (p.double_pos _).le (p.double_anti (by omega)) 2
    calc _ ≤ _ := h1
      _ ≤ (C ^ 2 + 1) * (((2 * R : ℕ) : ℝ) / r) ^ (2 + 2 * η) * double i j ν R ^ 2 := by
        gcongr
        linarith
      _ = _ := by ring
  refine ⟨hR₁, ?_, fun z hz hzR => ?_⟩
  · have h1 := hs 1 le_rfl (by omega)
    rw [Nat.cast_one, div_one] at h1
    have h2 := hx 0
    rw [radius_zero] at h2
    calc _ ≤ double i j ν 0 ^ 2 / double i j ν 1 ^ 2 * double i j ν 1 ^ 2 := by
          rwa [div_mul_cancel₀ _ (by positivity)]
      _ ≤ D * double i j ν 1 ^ 2 := by gcongr; exact le_add_of_nonneg_left zero_le_one
      _ ≤ D * ((C ^ 2 + 1) * double i j ν R ^ 2 * ((2 * R : ℕ) : ℝ) ^ (2 + 2 * η)) := by gcongr
      _ = _ := by ring
  · refine ((hx z).trans (hs _ hz hzR)).trans ?_
    rw [mul_assoc D, mul_assoc D]
    exact le_mul_of_one_le_left (by positivity) hD

/-- The row sums over a layer at a record. -/
theorem row_layer (h : Setting β ν i j) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C > 0, Late i j ν η C₀ fun R => ∀ v : ℝ, 1/R ≤ v → v ≤ 1 → ∀ x ∈ slab 1 1 R,
      ∑ y ∈ slab 1 1 R with |((y 0 : ℤ) : ℝ) - x 0| ≤ v * R,
        link ν.toMeasure (amp i j x) (amp i j y) ≤ C * unit i j ν R * v ^ (1 - 2 * η) := by
  have p := profile h.state h.ne
  obtain ⟨A, hA, R₀, hrec'⟩ := charge_record h hη C₀
  obtain ⟨B, hB, hb⟩ := Face.layer_sum hη hη'
  refine ⟨B * A * 2 ^ (2 + 2 * η), by positivity, R₀, fun R hR hrec v hv hv₁ x hx => ?_⟩
  obtain ⟨hR₁, h0, h1⟩ := hrec' R hR hrec
  have hR₂ : (0:ℝ) < R := by exact_mod_cast hR₁
  have hv₀ : 0 < v := (by positivity : (0:ℝ) < 1/R).trans_le hv
  have hvR : 1 ≤ v * R := by rwa [div_le_iff₀ hR₂] at hv
  have hm : 1 ≤ ⌊v * R⌋₊ := Nat.one_le_floor_iff _ |>.mpr hvR
  have h2 := hb (charge i j 2 ν) (A * double i j ν R ^ 2) (2 * R) ⌊v * R⌋₊ (by positivity)
    (by omega) hm h0 h1 fun z => p.double_charge_nonneg z
  have hN₃ : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have hq : ((N:ℝ) - 2) / (2 * N) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h3 : ∑ y ∈ slab 1 1 R with |((y 0 : ℤ) : ℝ) - x 0| ≤ v * R, charge i j 2 ν (y - x) ≤
      ∑ z ∈ box (2 * R) with (z 0).natAbs ≤ ⌊v * R⌋₊, charge i j 2 ν z := by
    rw [← Finset.sum_image (g := fun y => y - x) (f := fun z => charge i j 2 ν z)
      fun _ _ _ _ he => sub_left_injective he]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ =>
      p.double_charge_nonneg z
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← radius_le]
      have := radius_add y (-x)
      rw [radius_neg, ← sub_eq_add_neg] at this
      have := Source.slab_radius hx
      have := Source.slab_radius hy
      omega
    · refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
      exact hy'
  have h4 : 0 ≤ ∑ y ∈ slab 1 1 R with |((y 0 : ℤ) : ℝ) - x 0| ≤ v * R, charge i j 2 ν (y - x) :=
    Finset.sum_nonneg fun y _ => p.double_charge_nonneg _
  simp only [Source.link_amp h.state h.ne, ← Finset.mul_sum]
  calc _ ≤ 1 * ∑ y ∈ slab 1 1 R with |((y 0 : ℤ) : ℝ) - x 0| ≤ v * R, charge i j 2 ν (y - x) :=
        mul_le_mul_of_nonneg_right hq h4
    _ ≤ B * (A * double i j ν R ^ 2) * ((2 * R : ℕ) : ℝ) ^ (2 + 2 * η) *
        (⌊v * R⌋₊ : ℝ) ^ (1 - 2 * η) := by
      rw [one_mul]
      exact h3.trans h2
    _ ≤ B * (A * double i j ν R ^ 2) * ((2 * R : ℕ) : ℝ) ^ (2 + 2 * η) *
        (v * R) ^ (1 - 2 * η) := by
      gcongr
      · linarith
      · exact Nat.floor_le (by positivity)
    _ = B * A * 2 ^ (2 + 2 * η) * ((R:ℝ) ^ (2 + 2 * η) * (R:ℝ) ^ (1 - 2 * η) *
        double i j ν R ^ 2) * v ^ (1 - 2 * η) := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) hR₂.le, Real.mul_rpow hv₀.le hR₂.le]
      push_cast
      ring
    _ = _ := by
      rw [← Real.rpow_add hR₂, show 2 + 2 * η + (1 - 2 * η) = ((3:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast, unit]

/-- The row sums over a cube at a record. -/
theorem row_cube (h : Setting β ν i j) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C > 0, Late i j ν η C₀ fun R => ∀ v : ℝ, 1/R ≤ v → v ≤ 1 → ∀ x ∈ slab 1 1 R,
      ∑ y ∈ slab 1 1 R with ∀ c, |((y c : ℤ) : ℝ) - x c| ≤ v * R,
        link ν.toMeasure (amp i j x) (amp i j y) ≤ C * unit i j ν R * v ^ (1 - 2 * η) := by
  obtain ⟨C, hC, R₀, hc⟩ := row_layer h hη hη' C₀
  refine ⟨C, hC, R₀, fun R hR hrec v hv hv₁ x hx => le_trans ?_ (hc R hR hrec v hv hv₁ x hx)⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun y _ hy => hy 0) fun y _ _ => ?_
  rw [Source.link_amp h.state h.ne]
  have hN₃ : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  exact mul_nonneg (div_nonneg (by linarith) (by linarith))
    ((profile h.state h.ne).double_charge_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
