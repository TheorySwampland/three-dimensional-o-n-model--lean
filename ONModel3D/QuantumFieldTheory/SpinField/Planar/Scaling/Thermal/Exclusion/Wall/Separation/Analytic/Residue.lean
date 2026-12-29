module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.RelativeStep

/-! Discard the Taylor residue at any one location of a separated
angular table. This is used to pair a microscopic translation shell
with an exterior test before differentiating the moving position. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap

open Filter NonGaussian MeasureTheory
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Shell (mirror mirror_nonneg mirror_bound_of_twist)
open Stress.Fixed.Construction.Displacement (cost_pos inBox_bounded)
open Stress.Fixed.Construction
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Y : ι → Probe}

theorem thin (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hy : Walk.Priced l N Y) :
    Thin (steps l) (N ∘ Prod.snd) (error N Y) := by
  intro δ hδ hδ'
  obtain ⟨p,C,hC,h⟩ := hy
  obtain ⟨D,hD,hb⟩ := mirror_bound_of_twist free_at_chi ht
  let a := δ/64
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; linarith
  let M := D * (C/a^p)
  have hM : 0 < M := by unfold M; positivity
  have hs : Tendsto Prod.fst (steps l) (𝓝 (0:ℝ)) :=
    (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
  have hg := hs.const_mul (2*Displacement.cost*(2/δ)^2*M)
  rw [mul_zero] at hg
  refine squeeze_zero' (.of_forall fun _ => mirror_nonneg ..) ?_ hg
  refine eventually_curry_iff.mpr ?_
  have hu : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu.eventually_le_const
    (show (0:ℝ)<δ/16 by positivity)] with u hp hq
  change 0 < u at hp
  change u ≤ δ/16 at hq
  have hL : Tendsto (fun i => (⌊δ*N i⌋₊:ℝ)/N i) l (𝓝 δ) :=
    (tendsto_nat_floor_mul_div_atTop hδ.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hL.eventually_const_le (half_lt_self hδ),
    ((tendsto_nat_floor_mul_atTop _ hp).comp hn).eventually (eventually_gt_atTop 0),
    ((tendsto_nat_floor_mul_atTop _ ha).comp hn).eventually (eventually_gt_atTop 0),
    h u hp (by linarith),h a ha ha'] with i hi hL' hw hw' h₁ h₂
  let L := ⌊δ*N i⌋₊
  let w := ⌊u*N i⌋₊
  have hN : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have he : δ/2 * N i ≤ (L:ℝ) := (le_div_iff₀ hN).mp hL'
  have hq' : 8*⌊a*N i⌋₊ < L/2 := by
    have hv := Nat.floor_le (by positivity : 0 ≤ a*N i)
    have hv' : 32*(⌊a*N i⌋₊:ℝ) ≤ L := by
      unfold a at hv ⊢
      linarith only [hv,he]
    have : 32*⌊a*N i⌋₊ ≤ L := by exact_mod_cast hv'
    change 0 < ⌊a*N i⌋₊ at hw'
    omega
  obtain ⟨hX,hx,hp'⟩ := h₂
  have hm : mirror (freeState betaChi) (Y i) (L/2) ≤ M :=
    (hb _ hw' _ hX.1 (inBox_bounded _ hX hx).memLp hx _ hq').trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀' (pow_pos ha p)).mpr hp') hD.le)
  have hw₁ : (w:ℝ) ≤ u*N i := Nat.floor_le (by positivity)
  have hw₂ : 8*w ≤ L := by
    have : 8*(w:ℝ) ≤ L := by
      linarith only [hw₁,he,mul_le_mul_of_nonneg_right hq hN.le]
    exact_mod_cast this
  have hl : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) he
  have hd : (w:ℝ)/L ≤ u*(2/δ) := by
    rw [div_le_iff₀ hl,mul_assoc]
    refine hw₁.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith only [he]
  have hc := cost_pos
  refine (bound (inBox_bounded _ h₁.1 h₁.2.1) hp hw hw₂ 2).trans ?_
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc.le)) hp.le) hm (mirror_nonneg ..)
      (by positivity)).trans_eq ?_
  field_simp

variable {m : ℕ} {X : ι → Fin m → Probe} {W : ι → Probe}
    {x : ι → Fin m → Site} {r D : ℝ}

theorem replace (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1)
    (hX : ∀ k, Walk.Priced l N (fun i => X i k))
    (hr : 0 < r) (hu : r ≤ 1) (hz : ∀ᶠ i in l, Walk.Clear (N i) r (W i) (x i))
    (k : Fin m) (hy : Walk.Priced l N Y) (hc : Walk.Priced l N (precise N Y))
    (he : Tendsto (fun i => value (W i) (x i) (Function.update (X i) k
      (precise N Y i))) l (𝓝 D)) :
    Tendsto (fun z => value (W z.2) (x z.2) (Function.update (X z.2) k
      (step z.1 (N z.2) 2 (Y z.2)))) (steps l) (𝓝 D) := by
  have hi : Tendsto Prod.snd (steps l) l := tendsto_snd.mono_left curry_le_prod
  have h₁ := (thin ht hn hy).erase (x := fun z : ℝ × ι => x z.2) ht (hn.comp hi) (error_price ht hn hy hc)
    (fun z => hw z.2) (Y := fun z : ℝ × ι => X z.2) (W := fun z : ℝ × ι => W z.2)
    (fun j => (hX j).extend _) hr hu (hi.eventually hz) k
  have h₂ := h₁.add ((ratio_limit hn).mul (he.comp hi))
  rw [one_mul,zero_add] at h₂
  obtain ⟨_,_,hlocal⟩ := Walk.costs hX hr hu
  obtain ⟨_,_,_,hstep⟩ := step_price ht hn hy
  obtain ⟨_,_,_,hcenter⟩ := hc
  refine h₂.congr' ?_
  filter_upwards [hi.eventually hlocal,hstep r hr hu,hi.eventually (hcenter r hr hu)]
    with z h₃ h₄ h₅
  have hW : Stress.Fixed.IsBoundedObservable (W z.2) := ⟨(hw _).1,1,(hw _).2⟩
  rw [error_eq,← value_sub (fun j => (h₃ j).1) k h₄.1 (h₅.1.smul _) hW,value_smul]
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap
