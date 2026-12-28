module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law

/-!
# A finite list of magnetic tests around any center

The list for the reference cube is dilated and translated. It replaces
every bounded lattice window around the center, and it is fixed before
the spacing, the window and its weights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTInfra.Lattice.MaximalCorrelation renaming translate → slide
open Current.Lattice.Layer (mesh mesh_pos)
open Current.Lattice.Identify (sampled unit_power)
open Recovery.Smooth (center cube_eq_ball cube_bound)
open Scaling.Collision (cell)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C d : ℝ} {s : Spacing} {a : ℕ → Spacing}

/-- One finite list for all bounded windows around the center. -/
theorem net_at (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (c : Point 2) (s : Spacing)
    (hC : 0 < C) (hd : 0 < d) :
    ∃ I : Finset (SpinTest 2), (∀ f ∈ I, Around c s.val f) ∧ ∀ᶠ k in atTop,
      ∀ V : Finset Site, (∀ x ∈ V, (a k).val * ‖x‖ ≤ 6 / 7 * s.val) → ∀ w : Site → ℝ,
        (∀ x ∈ V, |w x| ≤ C * mesh z (a k)) → ∀ j : Fin 2, ∃ f ∈ I,
          (∫ σ, |(∑ x ∈ V, w x * (σ (cell (a k) c + x)).val j) - sampled z S (a k) σ f|
            ∂ν.toMeasure) ≤ d := by
  classical
  have hs : 0 < s.val := s.property
  have hμ := Scaling.FirstZero.Ball.law_ne_zero h.nondegenerate
  let b : ℕ → Spacing := fun k => ⟨(a k).val / s.val, div_pos (a k).property hs⟩
  have hb : Vanishing b := by
    change Tendsto (fun k => (a k).val / s.val) atTop (𝓝 0)
    simpa using Tendsto.div_const (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha) s.val
  have hab (k : ℕ) : (a k).val = s.val * (b k).val := (mul_div_cancel₀ _ hs.ne').symm
  have hu := unit_power hν hS h hb ha hab 1
  simp only [pow_one] at hu
  have hp := Real.rpow_pos_of_pos hs (-Δ)
  let C' := C * s.val ^ 3 * (2 * s.val ^ (-Δ))
  have hC' : 0 < C' := by positivity
  obtain ⟨I₀, hI, hn⟩ := Recovery.Smooth.net_of_limit hν hS h.convergence.1 hμ C' (d / 2) hC'
    (half_pos hd)
  let v (k : ℕ) : Site := cell (a k) c - cell (b k) center
  have hloc (x : ℕ → Spacing) (hx : Vanishing x) (y : Point 2) :
      Tendsto (fun k => location (x k) (cell (x k) y)) atTop (𝓝 y) := by
    have h := Current.Lattice.Bound.tendsto_cell (n := 1) hx (tendsto_const_nhds (x := fun _ => y))
    exact tendsto_pi_nhds.mp h 0
  have hv : Tendsto (fun k => location (a k) (v k)) atTop (𝓝 (c - s.val • center)) := by
    refine ((hloc a ha c).sub ((hloc b hb center).const_smul s.val)).congr fun k => ?_
    funext i
    simp only [location, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, mul_sub, hab k,
      mul_assoc]
  have hr : Tendsto (fun k => (z (b k)).val / (z (a k)).val * s.val⁻¹ ^ 3) atTop
      (𝓝 (s.val ^ (Δ - 3))) := by
    have h₁ := (hu.inv₀ hp.ne').mul_const (s.val⁻¹ ^ 3)
    have h₂ : (s.val ^ (-Δ))⁻¹ * s.val⁻¹ ^ 3 = s.val ^ (Δ - 3) := by
      rw [← Real.rpow_neg hs.le, neg_neg, Real.rpow_sub hs, inv_pow, div_eq_mul_inv]
      norm_cast
    rw [h₂] at h₁
    refine h₁.congr fun k => ?_
    rw [inv_div]
  obtain ⟨B, hB, hsmall⟩ := small_reading hν hS h (‖c‖ + s.val * 5 + 1)
  have he : 0 < d / 2 / B := by positivity
  have hdiff := (eventually_all_finset I₀).mpr fun f hf =>
    moved_limit f (hI f hf).1 s hv hr he
  refine ⟨I₀.image (carried Δ s c), fun f hf => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact carried_around Δ s c (hI g hg)
  have hnear : ∀ᶠ k in atTop, ‖location (a k) (v k) - (c - s.val • center)‖ ≤ 1 := by
    have h := Metric.tendsto_nhds.mp hv 1 one_pos
    exact h.mono fun k hk => by rw [← dist_eq_norm]; exact hk.le
  have hoff : ∀ᶠ k in atTop, ‖location (b k) (cell (b k) center) - center‖ < 1 / 7 := by
    have h := Metric.tendsto_nhds.mp (hloc b hb center) (1 / 7) (by norm_num)
    exact h.mono fun k hk => by rwa [← dist_eq_norm]
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hb).eventually hn,
    (Ratio.tendsto_atBot_of_vanishing ha).eventually hsmall, hdiff, hnear, hoff,
    hu.eventually_le_const (by linarith : s.val ^ (-Δ) < 2 * s.val ^ (-Δ))]
    with k hn hsmall hdiff hnear hoff hunit V hV w hw j
  let o := cell (b k) center
  let V' := V.map (Equiv.addRight o).toEmbedding
  let w' (y : Site) := w (y - o)
  have hV' : (V' : Set Site) ⊆ location (b k) ⁻¹' cube := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    change location (b k) (x + o) ∈ cube
    rw [cube_eq_ball, Metric.mem_ball, dist_eq_norm]
    have hx' : location (b k) (x + o) - center =
        location (b k) x + (location (b k) o - center) := by
      funext i
      simp only [location, Pi.add_apply, Pi.sub_apply, Int.cast_add]
      ring
    have hx'' : ‖location (b k) x‖ ≤ 6 / 7 := by
      have hn : ‖location (b k) x‖ = (b k).val * ‖x‖ := norm_sample_site (b k) x
      rw [hn]
      have h₁ := hV x hx
      rw [hab k, mul_assoc, mul_comm (6 / 7 : ℝ)] at h₁
      exact le_of_mul_le_mul_left h₁ hs
    rw [hx']
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hw' : ∀ y ∈ V', |w' y| ≤ C' * (b k).val ^ 3 * (z (b k)).val := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hz : 0 < (z (b k)).val := (z (b k)).property
    have h₁ := hw x hx
    change |w (x + o - o)| ≤ _
    rw [add_sub_cancel_right]
    refine h₁.trans ?_
    rw [div_le_iff₀ hz] at hunit
    rw [mesh, hab k]
    have hb₀ : 0 < (b k).val := (b k).property
    calc
      _ = C * s.val ^ 3 * (b k).val ^ 3 * (z (a k)).val := by ring
      _ ≤ C * s.val ^ 3 * (b k).val ^ 3 * (2 * s.val ^ (-Δ) * (z (b k)).val) := by gcongr
      _ = _ := by ring
  obtain ⟨f, hf, hf'⟩ := hn V' hV' w' hw' j
  refine ⟨carried Δ s c f, Finset.mem_image_of_mem _ hf, ?_⟩
  let q : SpinTest 2 := ((z (b k)).val / (z (a k)).val * s.val⁻¹ ^ 3) •
    moved s (location (a k) (v k)) f
  have hcenter : ‖center‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i => ?_
    fin_cases i <;> simp [center]
  have hball (u : Point 2) (hu : ‖u‖ ≤ ‖c‖ + s.val * 2 + 1) (y : Point 2)
      (hy : f (s.val⁻¹ • (y - u)) ≠ 0) : ‖y‖ ≤ ‖c‖ + s.val * 5 + 1 := by
    have h₁ := cube_bound ((hI f hf).2 (subset_tsupport _ hy))
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_le_iff₀ hs] at h₁
    have h₂ := norm_add_le (y - u) u
    rw [sub_add_cancel] at h₂
    linarith
  have hc₀ : ‖c - s.val • center‖ ≤ ‖c‖ + s.val * 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcenter hs.le)
  have hloc₀ : ‖location (a k) (v k)‖ ≤ ‖c‖ + s.val * 2 + 1 := by
    have h₂ := norm_add_le (location (a k) (v k) - (c - s.val • center)) (c - s.val • center)
    rw [sub_add_cancel] at h₂
    linarith
  have h₂ := hsmall (q - carried Δ s c f) (d / 2 / B) he (hdiff f hf) fun y hy => by
    by_cases hq : f (s.val⁻¹ • (y - location (a k) (v k))) = 0
    · refine hball (c - s.val • center) (by linarith) y fun h₀ => hy ?_
      change ((z (b k)).val / (z (a k)).val * s.val⁻¹ ^ 3) •
        f (s.val⁻¹ • (y - location (a k) (v k))) -
        s.val ^ (Δ - 3) • f (s.val⁻¹ • (y - (c - s.val • center))) = 0
      rw [hq, h₀, smul_zero, smul_zero, sub_self]
    · exact hball _ hloc₀ y hq
  rw [mul_div_cancel₀ _ hB.ne'] at h₂
  have hval (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val := by
    have h : Continuous fun σ : SpinConfiguration 2 => σ x := continuous_apply x
    exact continuous_subtypeVal.comp h
  have hspin (V : Finset Site) (w : Site → ℝ) (p : Site → Site) :
      Continuous fun σ : SpinConfiguration 2 => ∑ x ∈ V, w x * (σ (p x)).val j :=
    continuous_finsetSum _ fun x _ => continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hval (p x)))
  have hread (t : Spacing) (g : SpinTest 2) : Continuous fun σ => sampled z S t σ g :=
    (continuous_eval_const g).comp ((lattice_scaled hS z).continuous _)
  have hX : Continuous fun σ : SpinConfiguration 2 =>
      |(∑ y ∈ V', w' y * (σ y).val j) - sampled z S (b k) σ f| :=
    ((hspin V' w' id).sub (hread (b k) f)).abs
  have h₁ := (Stress.Fixed.integral_translate hν (v k) hX.measurable).trans_le hf'
  have he₁ (σ : SpinConfiguration 2) :
      |(∑ y ∈ V', w' y * (slide (v k) σ y).val j) - sampled z S (b k) (slide (v k) σ) f| =
        |(∑ x ∈ V, w x * (σ (cell (a k) c + x)).val j) - sampled z S (a k) σ q| := by
    rw [sampled_moved hS z (hab k), Finset.sum_map]
    congr 2
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hx : v k + (x + o) = cell (a k) c + x := by simp only [v, o]; abel
      change w (x + o - o) * (σ (v k + (x + o))).val j = _
      rw [add_sub_cancel_right, hx]
    · exact (map_smul (sampled z S (a k) σ) _ _).symm
  simp only [he₁] at h₁
  have hi {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  let A : SpinConfiguration 2 → ℝ := fun σ => ∑ x ∈ V, w x * (σ (cell (a k) c + x)).val j
  have hY : Continuous A := hspin V w fun x => cell (a k) c + x
  have i₁ : Integrable (fun σ => |A σ - sampled z S (a k) σ (carried Δ s c f)|) ν.toMeasure :=
    hi (hY.sub (hread _ _)).abs
  have i₂ : Integrable (fun σ => |A σ - sampled z S (a k) σ q|) ν.toMeasure :=
    hi (hY.sub (hread _ _)).abs
  have i₃ : Integrable (fun σ => |sampled z S (a k) σ (q - carried Δ s c f)|) ν.toMeasure :=
    hi (hread _ _).abs
  have hpt (σ : SpinConfiguration 2) : |A σ - sampled z S (a k) σ (carried Δ s c f)| ≤
      |A σ - sampled z S (a k) σ q| + |sampled z S (a k) σ (q - carried Δ s c f)| := by
    rw [map_sub]
    exact abs_sub_le _ _ _
  calc
    _ ≤ ∫ σ, (|A σ - sampled z S (a k) σ q| + |sampled z S (a k) σ (q - carried Δ s c f)|)
        ∂ν.toMeasure := integral_mono i₁ (i₂.fun_add i₃) hpt
    _ = _ := integral_add i₂ i₃
    _ ≤ d := (add_le_add h₁ h₂).trans_eq (add_halves d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
