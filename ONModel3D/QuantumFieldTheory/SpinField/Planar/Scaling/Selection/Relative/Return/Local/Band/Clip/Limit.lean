module

public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! A Lipschitz function of finitely many (L^2) readings preserves
coordinatewise (L^2) convergence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Filter MeasureTheory
open scoped BigOperators NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] {C : ℝ≥0} {g : (ι → ℝ) → ℝ}

/-- A Lipschitz function of finitely many square-integrable readings is
square-integrable on a finite measure space. -/
theorem lip_mem [IsFiniteMeasure μ] {X : ι → Ω → ℝ}
    (hg : LipschitzWith C g) (hx : ∀ i, MemLp (X i) 2 μ) :
    MemLp (fun ω => g (fun i => X i ω)) 2 μ := by
  have hX : MemLp (fun (ω : Ω) (i : ι) => X i ω) 2 μ := MemLp.of_eval hx
  refine ((hX.norm.const_mul (C : ℝ)).add (memLp_const ‖g 0‖)).mono'
    (hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun ω => by
    calc
      ‖g (fun i => X i ω)‖ ≤ ‖g (fun i => X i ω) - g 0‖ + ‖g 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (C : ℝ) * ‖fun i => X i ω‖ + ‖g 0‖ :=
        add_le_add (by simpa using hg.norm_sub_le (fun i => X i ω) 0) le_rfl

/-- Coordinatewise convergence in (L^2) gives convergence of any Lipschitz
function of the readings whenever the composed functions belong to (L^2). -/
theorem lip_limit {X : ι → Ω → ℝ} (hx : ∀ i, MemLp (X i) 2 μ)
    {Y : ℕ → ι → Lp ℝ 2 μ}
    (h : ∀ i, Tendsto (fun N => Y N i) atTop (𝓝 ((hx i).toLp _)))
    (hg : LipschitzWith C g) (hxg : MemLp (fun ω => g (fun i => X i ω)) 2 μ)
    (hyg : ∀ N, MemLp (fun ω => g (fun i => Y N i ω)) 2 μ) :
    Tendsto (fun N => (hyg N).toLp _) atTop (𝓝 (hxg.toLp _)) := by
  classical
  let S (i : ι) := (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i).compLpL 2 μ
  let pack (Z : ι → Lp ℝ 2 μ) := ∑ i, S i (Z i)
  have hpack (Z : ι → Lp ℝ 2 μ) : ⇑(pack Z) =ᵐ[μ] fun ω i => Z i ω := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have hs (i : ι) : ∀ᵐ ω ∂μ, S i (Z i) ω = Pi.single i (Z i ω) :=
      ContinuousLinearMap.coeFn_compLpL _ _
    filter_upwards [ae_all_iff.mpr hs] with ω hω
    ext j
    simp [Finset.sum_apply, hω]
  let U (n : ℕ) := pack (Y n)
  let u := pack (fun i => (hx i).toLp _)
  have hU : Tendsto U atTop (𝓝 u) :=
    tendsto_finsetSum _ fun i _ => (S i).continuous.continuousAt.tendsto.comp (h i)
  have hu : ⇑u =ᵐ[μ] fun ω i => X i ω := by
    refine (hpack _).trans ?_
    filter_upwards [ae_all_iff.mpr fun i => (hx i).coeFn_toLp] with ω hω
    exact funext hω
  have hdist (n : ℕ) : dist ((hyg n).toLp _) (hxg.toLp _) ≤ (C : ℝ) * dist (U n) u := by
    simp only [dist_eq_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub ((hyg n).toLp _) (hxg.toLp _), Lp.coeFn_sub (U n) u,
      (hyg n).coeFn_toLp, hxg.coeFn_toLp, hpack (Y n), hu] with ω hd hdu hY hX hUn huω
    change U n ω = (fun i => Y n i ω) at hUn
    simpa only [hd, hdu, Pi.sub_apply, hY, hX, hUn, huω] using
      hg.norm_sub_le (fun i => Y n i ω) (fun i => X i ω)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hdist ?_
  simpa only [mul_zero] using
    tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hU)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
