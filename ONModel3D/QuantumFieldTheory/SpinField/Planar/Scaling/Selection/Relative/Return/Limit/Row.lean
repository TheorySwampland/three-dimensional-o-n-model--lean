module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Error
public import Mathlib.MeasureTheory.Function.LpOrder
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Weak limits preserve a probability row and its total variation
cost on a common space. The cost is taken on the whole row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter MeasureTheory
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow rowDistance)
open scoped ENNReal Topology

variable {α ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

theorem exists_weak_row {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : Ultrafilter α) (x : α → ι → H) {B : ℝ}
    (hB : ∀ i, ∀ᶠ n in (u : Filter α), ‖x n i‖ ≤ B) :
    ∃ y, WeakLimit (u : Filter α) x y := by
  classical
  choose y hy using fun i => exists_weak_limit u (fun n => x n i) (hB i)
  refine ⟨y,fun L => ?_⟩
  simpa only [ContinuousLinearMap.sum_comp_single] using
    tendsto_finsetSum Finset.univ (fun i _ => hy i (L.comp (.single ℝ (fun _ : ι => H) i)))

abbrev SquareRow (μ : Measure Ω) (ι : Type*) := ι → Lp ℝ 2 μ

def variation (x : SquareRow μ ι) : ℝ := ‖∑ i, |x i|‖

private theorem abs_scale (a : ℝ) (ha : 0 ≤ a) (f : Lp ℝ 2 μ) :
    |a • f| = a • |f| := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (a • f),Lp.coeFn_smul a f,Lp.coeFn_smul a |f|,
    Lp.coeFn_abs f] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg ha]

private theorem variation_convex (R : ℝ) :
    Convex ℝ {x : SquareRow μ ι | variation x ≤ R} := by
  intro x hx y hy a b ha hb hab
  change ‖∑ i, |(a • x+b • y) i|‖ ≤ R
  have hdom : (∑ i, |(a • x+b • y) i|) ≤
      a • (∑ i, |x i|) + b • (∑ i, |y i|) := by
    rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply,Pi.smul_apply]
    exact (abs_add_le ..).trans_eq (by rw [abs_scale _ ha,abs_scale _ hb])
  have hpos : 0 ≤ ∑ i, |(a • x+b • y) i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let u := ∑ i, |(a • x+b • y) i|
  let v := a • (∑ i, |x i|) + b • (∑ i, |y i|)
  have hnorm := HasSolidNorm.solid (show |u| ≤ |v| by
    rwa [abs_of_nonneg hpos,abs_of_nonneg (hpos.trans hdom)])
  refine hnorm.trans ((norm_add_le ..).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem variation_eq (x y : SquareRow μ ι) :
    variation (x-y) = lpNorm (fun ω => rowDistance (fun i => x i ω) (fun i => y i ω)) 2 μ := by
  rw [variation,Lp.norm_def,← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hi (i : ι) : ⇑|(x-y) i| =ᵐ[μ] fun ω => |x i ω-y i ω| := by
    refine (Lp.coeFn_abs _).trans ?_
    filter_upwards [Lp.coeFn_sub (x i) (y i)] with ω hw
    exact congrArg abs hw
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  simp only [rowDistance,Finset.sum_apply,hω]

theorem weak_variation {l : Filter α} [l.NeBot] {x y : α → SquareRow μ ι}
    {a b : SquareRow μ ι} (hx : WeakLimit l x a) (hy : WeakLimit l y b) {R : ℝ}
    (hR : ∀ᶠ n in l, variation (x n-y n) ≤ R) : variation (a-b) ≤ R := by
  have hlim : WeakLimit l (fun n => x n-y n) (a-b) :=
    fun L => by simpa only [map_sub] using (hx L).sub (hy L)
  have habs : LipschitzWith 1 (fun x : Lp ℝ 2 μ => |x|) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
      exact norm_abs_sub_abs _ _
  have hcont : Continuous (fun x : SquareRow μ ι => ∑ i, |x i|) :=
    continuous_finsetSum _ fun i _ => habs.continuous.comp (continuous_apply i)
  have hclosed : IsClosed {x : SquareRow μ ι | variation x ≤ R} :=
    isClosed_le hcont.norm continuous_const
  exact hlim.mem_closed (variation_convex R) hclosed hR

variable [IsProbabilityMeasure μ]

theorem weak_probability {l : Filter α} [l.NeBot] {x : α → SquareRow μ ι}
    {a : SquareRow μ ι} (ha : WeakLimit l x a)
    (hx : ∀ᶠ n in l, ∀ᵐ ω ∂μ, ProbabilityRow (fun i => x n i ω)) :
    ∀ᵐ ω ∂μ, ProbabilityRow (fun i => a i ω) := by
  have hconv : Convex ℝ (Set.Ici (0 : Lp ℝ 2 μ)) := by
    intro f hf g hg a b ha hb _
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf,(Lp.coeFn_nonneg g).mpr hg,
      Lp.coeFn_add (a • f) (b • g),Lp.coeFn_smul a f,Lp.coeFn_smul b g] with ω h₁ h₂ h₃ h₄ h₅
    rw [h₃,Pi.add_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  have hn (i : ι) : 0 ≤ a i := by
    have hi : WeakLimit l (fun n => x n i) (a i) := fun L => ha (L.comp (.proj i))
    exact hi.mem_closed hconv isClosed_Ici
      (hx.mono fun n h => (Lp.coeFn_nonneg _).mp (h.mono fun _ hw => hw.1 i))
  have hsum : ∑ i, a i = Lp.const 2 μ (1:ℝ) := by
    let L : SquareRow μ ι →L[ℝ] Lp ℝ 2 μ := ∑ i, .proj i
    have hlim : WeakLimit l (fun n => ∑ i, x n i) (∑ i, a i) := by
      intro U
      simpa only [L,ContinuousLinearMap.comp_apply,sum_apply,
        ContinuousLinearMap.proj_apply] using ha (U.comp L)
    apply hlim.mem_closed (convex_singleton _) isClosed_singleton
    filter_upwards [hx] with n h
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_finsetSum Finset.univ (x n),Lp.coeFn_const (p := 2) (μ := μ)
      (c := (1:ℝ))] with ω hw h₁ h₂
    rw [h₁,h₂,Finset.sum_apply]
    exact hw.2
  filter_upwards [ae_all_iff.mpr fun i => (Lp.coeFn_nonneg _).mpr (hn i),
    Lp.coeFn_finsetSum Finset.univ a,Lp.coeFn_const (p := 2) (μ := μ) (c := (1:ℝ))]
    with ω hw h₁ h₂
  refine ⟨hw,?_⟩
  rw [hsum,h₂,Finset.sum_apply] at h₁
  exact h₁.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
