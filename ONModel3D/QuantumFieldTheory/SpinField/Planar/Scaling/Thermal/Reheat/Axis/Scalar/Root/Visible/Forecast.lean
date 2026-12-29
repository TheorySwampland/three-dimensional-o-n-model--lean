module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Forecast.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Offset
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Clip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Project

/-! A finite menu of bounded magnetic readings approximates the
reflected square of any inner record with uniformly bounded fourth moment. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Infrared.Moving (Cell annulus)
open Plate.Lattice (abs_clip_le square square_split square_sub_clip_le)
open Stress.Fixed.Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem clipping_scale {ε D : ℝ} (hε : 0 < ε) :
    ∃ M > (0:ℝ), D^4 / M^2 ≤ ε/8 := by
  let M : ℝ := D^4 + 1 + 8/ε
  have hM : 0 < M := by dsimp [M]; positivity
  have h₁ : D^4 ≤ M := by dsimp [M]; linarith only [show (0:ℝ) ≤ 8/ε by positivity]
  have h₂ : 8/ε ≤ M := by dsimp [M]; linarith only [show 0 ≤ D^4 by positivity]
  refine ⟨M,hM,(div_le_iff₀ (sq_pos_of_pos hM)).mpr ?_⟩
  have he : D^4 * (8/ε) ≤ M*M := mul_le_mul h₁ h₂ (by positivity) hM.le
  have ht : D^4 * 8 ≤ M^2 * ε := calc
    D^4 * 8 = (D^4 * (8/ε)) * ε := by field_simp
    _ ≤ (M*M)*ε := mul_le_mul_of_nonneg_right he hε.le
    _ = _ := by ring
  rw [mul_comm (ε/8),← mul_div_assoc,le_div_iff₀ (by norm_num : 0 < (8:ℝ))]
  exact ht

theorem forecast_close {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band}
    {a z : ℕ → Spacing} {u : Spacing} {η c C : ℝ}
    (hS : IsRawField S) (h : Realization S b (lens ∘ a) (gain u ∘ z) Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    {V : ℕ → Ω → ℝ} {D : ℝ}
    (hv : ∀ᶠ k in atTop, Continuous (V k) ∧
      DependsOn (V k) (Forecast.layer (lens (a k)) (3/2) : Set Site) ∧
      (∫ σ, (V k σ)^4 ∂(XY.freeState (b k)).toMeasure) ≤ D^4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset Forecast.Expansion, ∀ᶠ k in atTop, ∃ p ∈ F,
      square (b k) (behind (a k) (V k) -
        behind (a k) (Forecast.evaluate hS (lens (a k)) (gain u (z k)) p)) ≤ ε := by
  classical
  obtain ⟨M,hM,hcut⟩ := clipping_scale (D := D) hε
  let d := ε / (8*M^2)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,X,hX⟩ := forecast_menu hS h hg hη hc hC (large ∘ a) hd
  let p (j : Fin N) : Forecast.Expansion := Finsupp.single (X j) M
  refine ⟨Finset.univ.image p,?_⟩
  filter_upwards [hv,hX,Tendsto.eventually_le_const zero_lt_one h.fine]
    with k ⟨hVc,hVs,hV₄⟩ hP ha
  let s := a k
  let μ := (XY.freeState (b k)).toMeasure
  let W (j : Fin N) : Ω → ℝ := Infrared.Moving.sample hS (lens s) (gain u (z k)) (X j).row
  let V₀ := Plate.Lattice.clip M (V k)
  let U (σ : Ω) := V₀ σ / M
  have hV₀ : Continuous V₀ := Plate.Lattice.continuous_clip M hVc
  have hU : Continuous U := hV₀.div_const M
  have hUs : DependsOn U (Forecast.layer (lens s) (3/2) : Set Site) :=
    fun _ _ he => congrArg (fun x => max (-M) (min M x) / M) (hVs he)
  have hUt : Test U 1 := ⟨hU.measurable,fun σ => by
    rw [show U σ = V₀ σ / M from rfl,abs_div,abs_of_pos hM,div_le_one hM]
    exact abs_clip_le hM.le _ _⟩
  obtain ⟨j,hj⟩ := hP U hUt hUs
  let R (σ : Ω) := U σ - W j σ
  let Z := swap s (fun σ => R σ / 2)
  have hW : Continuous (W j) := (Infrared.Moving.sample hS (lens s) (gain u (z k)) (X j).row).continuous
  have hWs : DependsOn (W j) (boxAt s : Set Site) := annular_depends hS s (gain u (z k)) (X j)
  have hVb : DependsOn (V k) (boxAt s : Set Site) :=
    fun _ _ he => hVs fun x hx => he _ (layer_subset ha hx)
  have hV₀s : DependsOn V₀ (boxAt s : Set Site) :=
    fun _ _ he => congrArg (fun x => max (-M) (min M x)) (hVb he)
  have hR : Continuous R := hU.sub hW
  have hRs : DependsOn R (boxAt s : Set Site) := fun _ _ he =>
    congrArg₂ (fun x y => x/M-y) (hV₀s he) (hWs he)
  have hZ : Continuous Z := swap_continuous s (hR.div_const 2)
  have hZs : DependsOn Z (Infrared.Panel.outer (lens ∘ a) (large ∘ a) k : Set Site) :=
    swap_depends a k (fun _ _ he => congrArg (· / 2) (hRs he))
  have hZt : Test Z 1 := ⟨hZ.measurable,fun σ => by
    let τ := σ ∘ displaced s
    change |(U τ - W j τ) / 2| ≤ 1
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_one (by norm_num : (0:ℝ) < 2)]
    have hw : |W j τ| ≤ 1 := (X j).bound _
    have hb : |U τ - W j τ| ≤ |U τ| + |W j τ| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (U τ) 0 (W j τ)
    exact hb.trans (by linarith only [hUt.2 τ,hw])⟩
  have hb := hj Z hZt hZs
  have hb' : (∫ σ, R σ * swap s R σ ∂μ) ≤ 2*d := by
    have he : (fun σ => Z σ * U σ - Z σ * W j σ) =
        fun σ => (R σ * swap s R σ)/2 := by
      funext σ
      change (R (σ ∘ displaced s) / 2) * U σ - (R (σ ∘ displaced s) / 2) * W j σ = _
      simp only [swap,R]
      ring
    have hi₁ : Integrable (fun σ => Z σ * U σ) μ :=
      (hZ.mul hU).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi₂ : Integrable (fun σ => Z σ * W j σ) μ :=
      (hZ.mul hW).integrable_of_hasCompactSupport (.of_compactSpace _)
    erw [← integral_sub hi₁ hi₂] at hb
    change |∫ σ, Z σ * U σ - Z σ * W j σ ∂μ| ≤ d at hb
    rw [he,integral_div] at hb
    linarith only [(le_abs_self _).trans hb]
  have hscale : V₀ - M • W j = fun σ => M * R σ := by
    funext σ
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,R,U]
    field_simp
  have hsquare : square (b k) (behind s V₀ - behind s (M • W j)) ≤ 2*M^2*d := by
    rw [show behind s V₀ - behind s (M • W j) = behind s (V₀ - M • W j) from rfl,
      square_behind (b k) s (hV₀.sub (hW.const_smul M)),hscale]
    calc
      _ = M^2 * (∫ σ, R σ * swap s R σ ∂μ) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun σ => by simp only [swap]; ring
      _ ≤ M^2 * (2*d) := mul_le_mul_of_nonneg_left hb' (sq_nonneg M)
      _ = _ := by ring
  have hnV := behind_negative s hVc hVb
  have hnV₀ := behind_negative s hV₀ hV₀s
  have hnW := behind_negative s (hW.const_smul M)
    (show DependsOn (M • W j) (boxAt s : Set Site) from
      fun _ _ he => congrArg (M * ·) (hWs he))
  have hc' : square (b k) (behind s (V k)-behind s V₀) ≤ ε/8 := by
    have h₄ : (∫ σ, (behind s (V k) σ)^4 ∂μ) ≤ D^4 :=
      (behind_fourth (b k) s hVc).trans_le hV₄
    exact (square_sub_clip_le (b k) hnV.1 hM h₄).trans hcut
  have hd' : 2*M^2*d = ε/4 := by
    dsimp [d]
    field_simp
    norm_num
  refine ⟨p j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
  dsimp only [p]
  rw [Forecast.evaluate_atom]
  change square (b k) (behind s (V k) - behind s (M • W j)) ≤ ε
  have hs := square_split (b k) hnV hnV₀ hnW
  rw [hd'] at hsquare
  linarith only [hs,hc',hsquare,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
