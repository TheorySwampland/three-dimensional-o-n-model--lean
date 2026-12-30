module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Heat
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-! A scalar observation of the radial flow determines each coefficient.
Multiplication by a power shifts the observed grading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law

open Filter Set
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats unitRadial radial)
open scoped Topology

private theorem series_zero {f : ℝ → ℂ} (hf : Summable f)
    (hfin : ∀ D, {d | d ≤ D ∧ f d ≠ 0}.Finite)
    (hz : ∀ᶠ r : ℝ in 𝓝[>] 0, HasSum (fun d => r^d • f d) 0) (D : ℝ) : f D = 0 := by
  classical
  by_contra hD
  let S := (hfin D).toFinset
  have hn : S.Nonempty := ⟨D,(hfin D).mem_toFinset.mpr ⟨le_rfl,hD⟩⟩
  let a := S.min' hn
  obtain ⟨ha,ha'⟩ := (hfin D).mem_toFinset.mp (Finset.min'_mem S hn)
  change a ≤ D at ha
  have hlow (d : ℝ) (hd : d < a) : f d = 0 := by
    by_contra h
    exact hd.not_ge (Finset.min'_le S _ ((hfin D).mem_toFinset.mpr ⟨hd.le.trans ha,h⟩))
  let g (d : ℝ) := if d = a then f a else 0
  have hg : ∑' d, g d = f a := by simp [g]
  have hl : Tendsto (fun r : ℝ => ∑' d, r^(d-a) • f d) (𝓝[>] 0) (𝓝 (∑' d, g d)) := by
    refine tendsto_tsum_of_dominated_convergence hf.norm (fun d => ?_) ?_
    · rcases lt_trichotomy d a with hd|hd|hd
      · simp [g,hlow d hd,hd.ne]
      · subst d
        simp [g]
      have ht : Tendsto (fun r : ℝ => r^(d-a)) (𝓝[>] 0) (𝓝 0) := by
        have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa only [Real.zero_rpow (sub_pos.mpr hd).ne'] using
          hh.rpow_const (p := d-a) (Or.inr (sub_pos.mpr hd).le)
      simpa only [g,ite_eq_right hd.ne',zero_smul] using ht.smul_const (f d)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with r hr d
    rcases lt_or_ge d a with hd|hd
    · simp [hlow d hd]
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one hr.1.le hr.2.le (sub_nonneg.mpr hd))
  rw [hg] at hl
  apply ha'
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [hz,self_mem_nhdsWithin] with r hr hp
  have he := hr.const_smul (r^(-a))
  rw [smul_zero] at he
  have hp' : 0 < r := hp
  simpa only [smul_smul,← Real.rpow_add hp',add_comm (-a),← sub_eq_add_neg] using he.tsum_eq.symm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {F G : H →L[ℂ] ℂ} {k r : ℝ}
local notation "T" => unitRadial J l p

private theorem expansion (hh : Heats J l p) (hs : Levels T)
    (hr : r ∈ Ioc (0:ℝ) 1) (F : H →L[ℂ] ℂ) (k : ℝ) (x : H) :
    HasSum (fun d => r^d • F (part T (d-k) x)) (r^k • F (radial J l p r x)) := by
  let e : ℝ ≃ ℝ := ⟨fun d => d-k,fun d => d+k,fun _ => sub_add_cancel ..,fun _ => add_sub_cancel_right ..⟩
  have he := F.hasSum ((radial J l p r).hasSum (hs.expansion x))
  have hu := e.hasSum_iff.mpr (he.const_smul (r^k))
  refine hu.congr_fun fun d => ?_
  symm
  change r^k • F (radial J l p r (part T (d-k) x)) = _
  rw [layer_power hh (part_mem _ _ _) hr,ContinuousLinearMap.map_smul_of_tower,smul_smul,
    ← Real.rpow_add hr.1,show k + (d-k) = d by linarith]

theorem coefficient (hh : Heats J l p) (hs : Levels T)
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0, F (radial J l p r x) = r^k • G (radial J l p r y)) (d : ℝ) :
    F (part T d x) = G (part T (d-k) y) := by
  let f (a : ℝ) := F (part T a x) - G (part T (a-k) y)
  have hsum : Summable f := by
    let e : ℝ ≃ ℝ := ⟨fun a => a-k,fun a => a+k,fun _ => sub_add_cancel ..,fun _ => add_sub_cancel_right ..⟩
    exact (F.hasSum (hs.expansion x)).summable.sub
      (e.summable_iff.mpr (G.hasSum (hs.expansion y)).summable)
  have hfin (D : ℝ) : {a | a ≤ D ∧ f a ≠ 0}.Finite := by
    refine ((hs.finite D).union ((hs.finite (D-k)).image (fun a => a+k))).subset ?_
    rintro a ⟨ha,hf⟩
    by_cases hx : part T a x = 0
    · have hy : part T (a-k) y ≠ 0 := fun h => hf (by simp [f,hx,h])
      exact Or.inr ⟨a-k,⟨by linarith only [ha],
        (Submodule.ne_bot_iff _).mpr ⟨_,part_mem _ _ _,hy⟩⟩,sub_add_cancel ..⟩
    exact Or.inl ⟨ha,(Submodule.ne_bot_iff _).mpr ⟨_,part_mem _ _ _,hx⟩⟩
  apply sub_eq_zero.mp
  refine series_zero hsum hfin ?_ d
  filter_upwards [he,Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with r hr hp
  have h : r ∈ Ioc (0:ℝ) 1 := ⟨hp.1,hp.2.le⟩
  have hu := (expansion hh hs h F 0 x).sub (expansion hh hs h G k y)
  simpa only [f,smul_sub,sub_zero,Real.rpow_zero,one_smul,hr,sub_self] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law
end
