module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Lattice
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The variance of a sum of smooth readings of the lattice spins which do not read the
empty axis, research/critical-state/work/moderate.md, section 1, item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (mean_mono mean_const_mul)
open Large.Sign (View view views IsSmooth)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}

omit [AddCommGroup T] [DecidableEq T] in
theorem views_ball {O : Set (View b)} (hO : IsOpen O) :
    IsOpen {z : Vertex T → View b | ∀ x, z (.inl x) ∈ O} := by
  have : {z : Vertex T → View b | ∀ x, z (.inl x) ∈ O} =
      ⋂ x : T, (fun z : Vertex T → View b => z (.inl x)) ⁻¹' O := by
    ext w
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun x => hO.preimage (continuous_apply (Sum.inl x : Vertex T))

variable {f : View b → ℝ} {O : Set (View b)} (hO : IsOpen O) (hb : Metric.closedBall 0 1 ⊆ O)
  (hf : ContDiffOn ℝ 1 f O)
include hO hb hf

omit [AddCommGroup T] [DecidableEq T] in
theorem smooth_total : IsSmooth (I := Vertex T) fun z => ∑ x : T, f (z (.inl x)) := by
  refine ⟨{z | ∀ x, z (.inl x) ∈ O}, views_ball hO, fun z hz x => hb ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact hz _
  · exact ContDiffOn.sum fun x _ => hf.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Vertex T => View b) (.inl x)).contDiff.contDiffOn
        fun z hz => hz x

omit [AddCommGroup T] in
theorem slope_total (x : T) {z : Vertex T → View b} (hz : ∀ i, ‖z i‖ ≤ 1) :
    Large.Sign.slope (fun z : Vertex T → View b => ∑ x : T, f (z (.inl x))) (.inl x) z =
      fderiv ℝ f (z (.inl x)) := by
  have hd (y : T) : HasFDerivAt f (fderiv ℝ f (z (.inl y))) (z (.inl y)) :=
    ((hf.differentiableOn one_ne_zero).differentiableAt
      (hO.mem_nhds (hb (mem_closedBall_zero_iff.mpr (hz _))))).hasFDerivAt
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ Finset.univ) =>
    (hd y).comp z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Vertex T => View b)
      (.inl y)).hasFDerivAt
  rw [Large.Sign.slope]
  change ContinuousLinearMap.comp (fderiv ℝ (fun z => ∑ x : T, (f ∘ fun z : Vertex T → View b =>
    z (.inl x)) z) z) _ = _
  refine (congrArg (fun L => ContinuousLinearMap.comp L _) h1.fderiv).trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have : (Sum.inl y : Vertex T) ≠ .inl x := fun h => hy (Sum.inl_injective h)
    simp [this]
  · exact fun h => (h (Finset.mem_univ x)).elim

variable {β s h K : ℝ} (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h)
  (hh1 : h ≤ 1) (p : Site →+ T) (hp : ∀ k, p (Pi.single k 1) ≠ 0)
  (hK : ∀ z ∈ Metric.closedBall (0 : View b) 1, ‖fderiv ℝ f z‖ ≤ K)
include hab hβ hs hs1 hh hh1 hp hK

/-- Item 3: smooth readings of the lattice spins outside the empty axis. -/
theorem smooth_variance_le :
    covariance (pendantAction β p a b s h) (fun σ => ∑ x, f (view b (σ (.inl x))))
        (fun σ => ∑ x, f (view b (σ (.inl x)))) ≤
      K ^ 2 * (Fintype.card T / (floor N * h)) := by
  let M := pendantModel hab hβ hs h p hp
  let S : Finset (Vertex T) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let F (z : Vertex T → View b) : ℝ := ∑ x : T, f (z (.inl x))
  have hF : IsSmooth F := smooth_total hO hb hf
  have hM : M.action = fun σ => pendantAction β p a b s h σ + -(s * Fintype.card T) :=
    funext (action_pendantModel hab hβ hs h p hp)
  have hA : Continuous M.action := by
    rw [hM]
    exact (continuous_pendant β p a b s h).add continuous_const
  have hN : 2 ≤ N.val := by
    have := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    rwa [Fintype.card_fin] at this
  have h1 := Large.Sign.variance_le_pair hN M S F hF (fun z w he => Finset.sum_congr rfl fun x _ =>
    congrArg f (he _ (Finset.mem_map_of_mem _ (Finset.mem_univ x)))) (fun _ => 1)
      fun _ _ => zero_lt_one
  have hv (σ : Vertex T → Spin N) (i : Vertex T) : ‖views b σ i‖ ≤ 1 :=
    Large.Sign.norm_view_le (σ i)
  have cp (i j : Vertex T) : Continuous (Large.Sign.pair b M.action i j) := by
    have hf (ε : Vertex T → ℤˣ) := Large.Sign.continuous_flip (N := N) (a := b) ε
    refine (continuous_finsetSum _ fun ε _ => (((continuous_coord i b).comp (hf ε)).mul
      ((continuous_coord j b).comp (hf ε))).mul (hA.comp (hf ε)).rexp).div₀
        (continuous_finsetSum _ fun ε _ => (hA.comp (hf ε)).rexp) fun σ => ?_
    exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have h2 (x y : T) : mean M.action (fun σ => Large.Sign.pair b M.action (.inl x) (.inl y) σ *
      ‖Large.Sign.slope F (.inl x) (views b σ)‖ ^ 2) ≤ K ^ 2 * mean (pendantAction β p a b s h)
        fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b := by
    have h3 := Large.Sign.mean_pair hA continuous_const (fun _ _ => rfl) (.inl x) (.inl y)
      (g := fun _ => K ^ 2) (a := b)
    have h4 : mean M.action (fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b * K ^ 2) =
        K ^ 2 * mean (pendantAction β p a b s h)
          fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b := by
      rw [← mean_const_mul, hM, mean_add_const]
      exact congrArg _ (funext fun σ => mul_comm _ _)
    rw [← h4, h3]
    refine mean_mono hA ((cp _ _).mul (Large.Sign.continuous_slope_norm hF _))
      ((cp _ _).mul continuous_const) fun σ => mul_le_mul_of_nonneg_left ?_
        (hidden_pair_nonneg M _ _ σ)
    rw [slope_total hO hb hf x (hv σ)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _ (mem_closedBall_zero_iff.mpr (hv σ _))) 2
  have h3 : covariance M.action (fun σ => F (views b σ)) (fun σ => F (views b σ)) =
      covariance (pendantAction β p a b s h) (fun σ => ∑ x, f (view b (σ (.inl x))))
        (fun σ => ∑ x, f (view b (σ (.inl x)))) := by
    rw [hM, covariance_add_const]
    rfl
  rw [h3] at h1
  refine h1.trans ?_
  simp only [S, Finset.sum_map, Function.Embedding.coeFn_mk, div_one, one_mul]
  calc _ ≤ ∑ x : T, ∑ y : T, K ^ 2 * mean (pendantAction β p a b s h)
        (fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h2 x y
    _ ≤ ∑ _x : T, K ^ 2 * (1 / (floor N * h)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (lattice_row_le hab hβ hs p hp hs1 hh1 hh x) (sq_nonneg K)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
