module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Change

/-! Uniform passage over the mirror height and the coefficient
of the canceled bond, followed by the high moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}

open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}

open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Heat (cosine)
open Heated.Exterior (gridWord)
open Heated.Insertion (mark far)
open Tangent (edgePair bondWord)

open Horizon (Scale image)
open QFTInfra.CFT
open Critical.Interaction hiding radius

variable {Q : FieldLaw 2} {m : Scale ν S hS p Q}
    {k H : ℕ → ℕ} {h t : ℝ}


private theorem mirror_le {x y w : ℝ} (hw : 0 < w) (hε : 0 < ε)
    (h : w⁻¹^2*(x-y) ≤ ε^2) : Real.sqrt x ≤ Real.sqrt y + ε*w := by
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),← mul_pow,mul_comm w ε] at h
  have hy : y ≤ Real.sqrt y ^ 2 := by
    rcases le_total 0 y with ha | ha
    · exact (Real.sq_sqrt ha).ge
    exact ha.trans (sq_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    by linarith only [h,hy,mul_nonneg (Real.sqrt_nonneg y) (mul_pos hε hw).le]⟩

def restrict (m : Scale ν S hS p Q) {v : ℕ → ℕ} (hv : StrictMono v) : Scale ν S hS p Q where
  base := m.base
  u := m.u ∘ v
  n := m.n ∘ v
  pos i := m.pos (v i)
  heat i := m.heat (v i)
  mesh := ⟨m.mesh.1.comp hv,Heated.Insertion.limit_comp m.mesh.2 hv.tendsto_atTop⟩
  small := m.small.comp hv.tendsto_atTop

theorem comparison (ht : 0 < t) (hε : 0 < ε)
    (hk : Tendsto (fun i => (pitch (k i):ℝ)/m.u i) atTop (𝓝 t)) (A : ℝ) :
    ∀ᶠ i in atTop, ∀ a : ℝ, |a| ≤ A → ∀ s : ℕ, 32*pitch (k i) ≤ s → s ≤ m.u i →
      mirror (m.law i) (remove (m.law i) a (test ν S p (m.law i) (k i))) s ≤
        mirror ν (remove ν a (test ν S p ν (k i))) s + ε * Unit.p ν (m.u i) := by
  by_contra hb
  obtain ⟨v,hv,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hb)
  push Not at hbad
  obtain ⟨j,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hv
  choose c hc s hs hs' hfail using fun i => hbad (j i)
  let y i := ((s i:ℝ)/m.u (v (j i)), c i)
  have hy (i) : y i ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-A) A := by
    have hp := (Nat.cast_pos.mpr (m.pos (v (j i))) : (0:ℝ) < m.u (v (j i)))
    exact ⟨⟨by positivity,(div_le_one hp).mpr (Nat.cast_le.mpr (hs' i))⟩,abs_le.mp (hc i)⟩
  obtain ⟨z,_,a,ha,hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hy
  let g := (v ∘ j) ∘ a
  have hg := hj.comp ha
  have hkg := hk.comp hg.tendsto_atTop
  have h₁ : 32*t ≤ z.1 := by
    refine le_of_tendsto_of_tendsto (hkg.const_mul 32) ((continuous_fst.tendsto z).comp hl) ?_
    filter_upwards with i
    change 32*((pitch (k (g i)):ℝ)/m.u (g i)) ≤ (s (a i):ℝ)/m.u (g i)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs (a i)) (Nat.cast_nonneg _)
  have h₂ := change (m := restrict m hg) (k := k ∘ g) (H := s ∘ a) (c := c ∘ a)
    ht (show 0 < z.1 by linarith only [ht,h₁]) hkg ((continuous_fst.tendsto z).comp hl) ((continuous_snd.tendsto z).comp hl)
  obtain ⟨i,hi⟩ := (h₂.eventually_le_const (sq_pos_of_pos hε)).exists
  exact (hfail (a i)).not_ge (mirror_le (Unit.p_pos m.base.free _) hε hi)

theorem replacement (m : Scale ν S hS p Q) (he : Budget.Eliminates ν) :
    ∃ A > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k : ℕ → ℕ,
      Tendsto (fun i => (pitch (k i):ℝ)/m.u i) atTop (𝓝 t) →
      ∀ᶠ i in atTop, ∃ a : ℝ, |a| ≤ A ∧ high (m.β i) 128
        (remove (m.law i) a (test ν S p (m.law i) (k i))) (m.u i) ≤ ε * Unit.p ν (m.u i) := by
  obtain ⟨A,hA,h⟩ := replace m.base he
  refine ⟨A,hA,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hk⟩ := h ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht k hv
  have hp := (hv.pos_mul_atTop ht.1 (tendsto_natCast_atTop_atTop.comp m.late))
  have hp' : Tendsto (fun i => pitch (k i)) atTop atTop := by
    have h₀ : Tendsto (fun i => (pitch (k i):ℝ)) atTop atTop :=
      hp.congr fun i => div_mul_cancel₀ _ (Nat.cast_pos.mpr (m.pos i)).ne'
    exact (tendsto_natCast_atTop_iff (R := ℝ)).mp h₀
  have hlate : Tendsto k atTop atTop := tendsto_atTop.mpr fun b =>
    (hp'.eventually_ge_atTop (pitch b)).mono fun i hi => by unfold pitch at hi; omega
  have hn := hv.mul m.small
  rw [mul_zero] at hn
  filter_upwards [m.rows,comparison ht.1 hδ hv A,hlate.eventually hk,
    hv.eventually_le_const ht.2,hn.eventually_le_const zero_lt_one] with i hr hc hi hd hsmall
  have hi' : (0:ℝ) < m.u i := Nat.cast_pos.mpr (m.pos _)
  have hn' : (0:ℝ) < m.n i := Nat.cast_pos.mpr (m.heat _)
  rw [div_mul_div_cancel₀ hi'.ne',div_le_one hn'] at hsmall
  exact hi (m.u i) (m.n i) (Nat.cast_le.mp hsmall) ((div_le_iff₀ hi').mp hd) _ hr hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
