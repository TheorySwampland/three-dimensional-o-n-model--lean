module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.CenterGap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Divergence

/-! The common factor for three long steps is at most one relative
to the actual lattice divergence. The other terms vanish with the
physical step, uniformly after taking the mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory NonGaussian
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Shell (mirror mirror_nonneg mirror_smul mirror_bound_of_twist)
open Stress.Fixed.Construction.Displacement (InBox central inBox_bounded)
open Stress.Fixed.Construction
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open NonGaussian.Threshold (free_at_chi)
open CenterGap (jump defect)

variable {ι : Type*} {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)}
    {Z : Experiment ι} {A B C : ℝ} {p d : ℕ}

def microscopic (Z : Experiment ι) (i : ι) : Probe :=
  (Z.N i:ℝ) • ∑ j, central j (Z.T j i)

private theorem decompose (Z : Experiment ι) (u : ℝ) (i : ι) :
    Z.divergence (u,i) =
      (∑ j, defect j u ⌊u*Z.N i⌋₊ (Z.T j i)) +
      ((⌊u*Z.N i⌋₊:ℝ)/u) • ∑ j, central j (Z.T j i) := by
  simp only [defect,Finset.sum_sub_distrib,Finset.smul_sum,sub_add_cancel]
  rw [Fin.sum_univ_three]
  rfl

private theorem compare (Z : Experiment ι) (i : ι) {u δ M : ℝ}
    (hu : 0 < u) (hδ : 0 < δ) (hM : 0 < M)
    (hw : 0 < ⌊u*Z.N i⌋₊) (hu' : u ≤ δ/16)
    (hh : δ/2 * Z.N i ≤ (⌊δ*Z.N i⌋₊:ℝ))
    (hx : ∀ j, InBox (freeState betaChi) ⌊u*Z.N i⌋₊ (Z.T j i))
    (hm : ∀ j, mirror (freeState betaChi) (Z.T j i) (⌊δ*Z.N i⌋₊/2) ≤ M) :
    mirror (freeState betaChi) (Z.divergence (u,i)) ⌊δ*Z.N i⌋₊ ≤
      (6*Displacement.cost*(2/δ)^2*M)*u +
        mirror (freeState betaChi) (Z.microscopic i) ⌊δ*Z.N i⌋₊ := by
  let h := ⌊δ*Z.N i⌋₊
  let w := ⌊u*Z.N i⌋₊
  have h₁ : (w:ℝ) ≤ u*Z.N i := Nat.floor_le (by positivity)
  have h₂ : 8*w ≤ h := by
    have h₃ : 8*(w:ℝ) ≤ h := by
      unfold h
      linarith only [h₁,hh,mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) (Z.N i))]
    exact_mod_cast h₃
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc := Displacement.cost_pos
  have hd : (w:ℝ)/h ≤ u*(2/δ) := by
    rw [div_le_iff₀ hp,mul_assoc]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hu.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    change δ/2 * Z.N i ≤ (h:ℝ) at hh
    linarith only [hh]
  have he j := CenterGap.local_defect (hx j) hw h₂ j u
  have hf j := ((hx j).central free_at_chi j).enlarge (by change w+1 ≤ h; omega)
  rw [decompose,microscopic]
  refine (Displacement.add_le free_at_chi (InBox.sum fun j _ => he j)
    ((InBox.sum fun j _ => hf j).smul _)).trans (add_le_add ?_ ?_)
  · refine (Displacement.sum_le free_at_chi (fun j _ => he j)).trans ?_
    have h₃ (j) : mirror (freeState betaChi) (defect j u w (Z.T j i)) h ≤
        2*Displacement.cost*(u*(2/δ))^2/u*M := by
      refine (CenterGap.bound (hx j) hu hw h₂ j).trans ?_
      exact mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity))
        hu.le) (hm j) (mirror_nonneg ..) (by positivity)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h₃ j)).trans_eq ?_
    rw [Fin.sum_univ_three]
    field_simp
    ring
  rw [mirror_smul,mirror_smul,abs_of_nonneg (by positivity : 0 ≤ (w:ℝ)/u),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hu).mpr h₁) (mirror_nonneg ..)

theorem Fits.centered (h : Z.Fits (U : Filter ι) p d A B C)
    (ht : Current.BoundedTwist) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (hz : Thin (U : Filter ι) Z.N Z.microscopic) : Z.Divergence V := by
  intro δ hδ hδ'
  obtain ⟨D,hD,hb⟩ := mirror_bound_of_twist free_at_chi ht
  let a := δ/64
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; linarith
  let M := D * (C/a^3)
  have hM : 0 < M := by unfold M; positivity
  have hi : Tendsto Prod.snd (V : Filter (ℝ × ι)) (U : Filter ι) :=
    tendsto_snd.mono_left (hV.trans curry_le_prod)
  have hu : Tendsto Prod.fst (V : Filter (ℝ × ι)) (𝓝 (0:ℝ)) :=
    (tendsto_fst.mono_left (hV.trans curry_le_prod)).mono_right nhdsWithin_le_nhds
  have hg := (hu.const_mul (6*Displacement.cost*(2/δ)^2*M)).add ((hz δ hδ hδ').comp hi)
  rw [mul_zero,zero_add] at hg
  refine squeeze_zero' (.of_forall fun _ => mirror_nonneg ..) ?_ hg
  apply Filter.Eventually.filter_mono hV
  refine eventually_curry_iff.mpr ?_
  have hu' : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu'.eventually_le_const
    (show (0:ℝ)<δ/16 by positivity)] with u hp hq
  change 0 < u at hp
  change u ≤ δ/16 at hq
  have hL : Tendsto (fun i => (⌊δ*Z.N i⌋₊:ℝ)/Z.N i) (U : Filter ι) (𝓝 δ) :=
    (tendsto_nat_floor_mul_div_atTop hδ.le).comp (tendsto_natCast_atTop_atTop.comp h.grows)
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0),
    hL.eventually_const_le (half_lt_self hδ),
    ((tendsto_nat_floor_mul_atTop _ hp).comp h.grows).eventually (eventually_gt_atTop 0),
    ((tendsto_nat_floor_mul_atTop _ ha).comp h.grows).eventually (eventually_gt_atTop 0),
    eventually_all.mpr (fun j => h.stress j u hp (by linarith)),
    eventually_all.mpr (fun j => h.stress j a ha ha')] with i hn hL' hw hw' h₁ h₂
  have hN : 0 < (Z.N i:ℝ) := Nat.cast_pos.mpr hn
  have he := (le_div_iff₀ hN).mp hL'
  refine compare Z i hp hδ hM hw hq he (fun j =>
    inBox_bounded _ (h₁ j).1 (h₁ j).2.1) ?_
  have hq' : 8*⌊a*Z.N i⌋₊ < ⌊δ*Z.N i⌋₊/2 := by
    have hv := Nat.floor_le (by positivity : 0 ≤ a*Z.N i)
    have hv' : 32*(⌊a*Z.N i⌋₊:ℝ) ≤ ⌊δ*Z.N i⌋₊ := by
      unfold a at hv ⊢
      linarith only [hv,he]
    have : 32*⌊a*Z.N i⌋₊ ≤ ⌊δ*Z.N i⌋₊ := by exact_mod_cast hv'
    change 0 < ⌊a*Z.N i⌋₊ at hw'
    omega
  intro j
  obtain ⟨hX,hx,hp'⟩ := h₂ j
  exact (hb _ hw' _ hX.1 (inBox_bounded _ hX hx).memLp hx _ hq').trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity : 0 < a^3)).mpr hp') hD.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
