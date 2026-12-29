module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Row

/-! Collision control follows from the full magnetic moments on the
chosen row and moving separated readings on all of its subsequences.
The cutoff is chosen before passing to the lattice limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical

open Stress.Fixed.Construction.ContactGrid

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {g : Fin m → RealTest}

theorem Points.uniform (hp : Points ν z K n) (l : Fin m → Fin 2)
    (hc : ContinuousOn (K m l) {y | Function.Injective y})
    {L : Set (Config 2 m)} (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y)
    (d : ℝ) (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ x : Fin m → Site, position (mesh (n j)) ∘ x ∈ L →
      |spinKernel ν z (mesh (n j)) l x - K m l (position (mesh (n j)) ∘ x)| < d := by
  by_contra! he
  have bad (i : ℕ) : ∃ j, i ≤ j ∧ ∃ x : Fin m → Site, position (mesh (n j)) ∘ x ∈ L ∧
      d ≤ |spinKernel ν z (mesh (n j)) l x - K m l (position (mesh (n j)) ∘ x)| := by
    obtain ⟨j,hj,hl⟩ := (he.and_eventually (eventually_ge_atTop i)).exists
    exact ⟨j,hl,hj⟩
  choose j hj x hx hb using bad
  obtain ⟨y,hy,φ,hφ,ht⟩ := hL.tendsto_subseq hx
  have hs : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hl := hp l y (hi y hy) (j ∘ φ) (hs.comp hφ.tendsto_atTop) (x ∘ φ) ht
  have hr := (hc.continuousAt ((isOpen_injective_config m).mem_nhds (hi y hy))).tendsto.comp ht
  have hdiff := (hl.sub hr).abs
  rw [sub_self,abs_zero] at hdiff
  obtain ⟨i,hh⟩ := (hdiff.eventually_lt_const hd).exists
  apply (hb (φ i)).not_gt
  simpa only [spinKernel,spinWord,Finset.prod_mul_distrib,Fin.prod_const,integral_const_mul,
    spinMoment,Function.comp_apply] using! hh

theorem Points.masked (hp : Points ν z K n) (hn : Tendsto n atTop atTop)
    (l : Fin m → Fin 2) (hc : ContinuousOn (K m l) {y | Function.Injective y})
    (hg : ∀ i, HasCompactSupport ⇑(g i)) (r : ℕ) :
    Tendsto (fun j => spinGrid ν z (mesh (n j)) l g (pairMask m r)) atTop
      (𝓝 (∫ y, pairMask m r y * (K m l y * magneticWeight g y))) := by
  let f := fun y => pairMask m r y * magneticWeight g y
  have hF : Continuous f := (pairMask_smooth m r).continuous.mul (continuous_magneticWeight g)
  have hf : HasCompactSupport f := (compact_magneticWeight hg).mul_left (f := pairMask m r)
  have hi : ∀ y ∈ tsupport f, Function.Injective y :=
    fun y hy => pairMask_injective m r y (tsupport_mul_subset_left hy)
  have he (y) : pairMask m r y * (K m l y * magneticWeight g y) = f y * K m l y := by
    unfold f
    ring
  simp_rw [he]
  exact tendsto_gridSum (mesh_vanishing.comp hn) hF hf hi hc (hp.uniform l hc hf hi)

theorem Points.omitted (hp : Points ν z K n) (hn : Tendsto n atTop atTop)
    (hS : IsRawField S) (hl : HasFieldLimit atTop (fun j => law ν S z (mesh (n j))) Q)
    (hm : RepresentsCompactMoments Q K) (l : Fin m → Fin 2)
    (hc : ContinuousOn (K m l) {y | Function.Injective y})
    (hg : ∀ i, HasCompactSupport ⇑(g i)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in atTop, ∀ᶠ j in atTop,
      |spinGrid ν z (mesh (n j)) l g (fun y => 1 - pairMask m r y)| < d := by
  have ht := tendsto_pairMask_integral (hm m l g hg).1
  have hf : Tendsto (fun j => spinGrid ν z (mesh (n j)) l g (fun _ => 1)) atTop
      (𝓝 (∫ y, K m l y * magneticWeight g y)) := by
    have h := (hl.2 m (fun i => componentTest (l i) (g i))).2.2
    rw [(hm m l g hg).2] at h
    exact h.congr fun j => magnetic_moment ν hS z (mesh (n j)) l hg
  filter_upwards [Metric.tendsto_nhds.mp ht d hd] with r hr
  rw [dist_comm,Real.dist_eq] at hr
  have hu := hf.sub (hp.masked hn l hc hg r)
  filter_upwards [hu.abs.eventually_lt_const hr] with j hj
  rw [spinGrid_sub ν z _ l hg (fun _ => 1)]
  exact hj


open Stress.Fixed.Gap.Screen.Approximation

theorem Points.collision (hp : Points ν z K n) (hn : Tendsto n atTop atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (mesh (n j))) Q)
    (hm : RepresentsCompactMoments Q K)
    (hc : ∀ m (l : Fin m → Fin 2), ContinuousOn (K m l) {y | Function.Injective y})
    {L : ℝ} (hL : 0 < L)
    (hb : ∀ᶠ j in atTop, (Report.unit ν (n j))⁻¹ ≤ L * Report.scale z (n j))
    (A d : ℕ) {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ k ≤ d, ∀ l : Fin k → Fin 2,
      SmallRows ν A (n j) l (C / Report.unit ν (n j)) δ ε := by
  have hD := mul_pos hC hL
  obtain ⟨u,hu,hg,hw⟩ := Report.smooth_majorant (A:ℝ) (C*L) hD.le
  have hall : ∀ᶠ r in atTop, ∀ k ≤ d, ∀ l : Fin k → Fin 2, ∀ᶠ j in atTop,
      SmallRows ν A (n j) l (C / Report.unit ν (n j)) (gap r) ε := by
    refine (eventually_all_finite (Set.finite_Iic d)).mpr fun k _ => eventually_all.mpr fun l => ?_
    let g : Fin k → RealTest := fun _ => u
    have hgc : ∀ i, HasCompactSupport ⇑(g i) := fun _ => hu
    have hx := hp.omitted hn hS hl hm (Fin.append l l) (hc _ _)
      (append_compact hgc) (sq_pos_of_pos he)
    filter_upwards [hx] with r hr
    filter_upwards [hr,hb,hn.eventually_gt_atTop 0] with j hj ht hj' Y p hY hP hs
    refine le_trans ?_ ((le_abs_self _).trans hj.le)
    refine row_le_grid hν l r hgc (fun _ => hg) (fun x hx => ?_)
      (fun x hx => mask_zero hj' le_rfl (hs x hx))
    have hz : |p x| ≤ (C * L * Report.scale z (n j))^k := by
      refine (hP x hx).trans (pow_le_pow_left₀ (div_nonneg hC.le
        (Report.unit_pos hν hj').le) ?_ _)
      rw [div_eq_mul_inv,mul_assoc]
      exact mul_le_mul_of_nonneg_left ht hC.le
    exact coefficient (f := g) (p := p) (x := x) hD.le hz
      (fun i => hw _ (site_bound hj' (hY x hx i)))
  obtain ⟨r,hr⟩ := hall.exists
  exact ⟨gap r,gap_pos r,(eventually_all_finite (Set.finite_Iic d)).mpr fun k hk =>
    eventually_all.mpr fun l => hr k hk l⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
