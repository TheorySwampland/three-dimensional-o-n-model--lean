module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.Filter.Finite

/-! The three pressure estimates at one advancing end suffice for
the sweep bound on the true source. Fix the angular mesh before
choosing finitely many bands and subdividing the moving end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Filter MeasureTheory Real Set
open Loop.Pressure (Arc Sweep band)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {M : Set ℂ → VonNeumannAlgebra H}
    {F : ℝ → ℝ} {m B C q D h Δ : ℝ}

structure Rates (x : H) (M : Set ℂ → VonNeumannAlgebra H) (m B C q D h : ℝ) : Prop where
  center : ∀ᶠ d in 𝓝[>] (0:ℝ),
    Allow (middle x M h d q) (d * (C * m ^ (-1/4 + 1/2000 : ℝ)))
  bands : ∀ r ∈ Ioc 0 q, ∃ a, Arc m B C r a ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), Allow (shell x M h d r) (d*a)
  tips : ∀ u ∈ Ioc 0 (h ^ (9/8 : ℝ)), ∀ᶠ d in 𝓝[>] (0:ℝ),
    Allow (terminal x M h d u) (d * (D * (h ^ (1/8 : ℝ) * log (exp 1 / h))))

private theorem fixed_sweep (hh : 0 ≤ h) (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, Arc m B C (band q j) (a j)) :
    Nonempty (Sweep m B C q D h
      (h * (C * m ^ (-1/4 + 1/2000 : ℝ) + (∑ j ∈ Finset.range n, a j) +
        D * (h ^ (1/8 : ℝ) * log (exp 1 / h))))) := by
  let u := C * m ^ (-1/4 + 1/2000 : ℝ)
  let w := D * (h ^ (1/8 : ℝ) * log (exp 1 / h))
  let v := u + (∑ j ∈ Finset.range n, a j) + w
  refine ⟨⟨Finset.range n,fun _ _ => v,fun _ => u,fun _ => w,fun j _ => a j,a,?_,
    .of_forall fun _ => ⟨integrableOn_const measure_Ioc_lt_top.ne,fun _ _ => le_rfl⟩,
    fun _ hε => .of_forall fun _ => le_add_of_nonneg_right hε.le,
    fun _ hε => .of_forall fun _ => le_add_of_nonneg_right hε.le,
    fun _ _ _ hε => .of_forall fun _ => le_add_of_nonneg_right hε.le,fun j _ => ha j⟩⟩
  intro ε hε
  refine .of_forall fun _ => ?_
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hh,smul_eq_mul]
  exact le_add_of_nonneg_right hε.le

theorem Rates.sweep (r : Rates x M m B C q D h) (v : Vacuum x) (hm : Seamless M)
    (hr : Round x M) (hq : 0 < q) (hh : h ∈ Ioc 0 (π/2)) :
    ∃ a, mass x M h ≤ ENNReal.ofReal a ∧ Nonempty (Sweep m B C q D h a) := by
  have hb (j : ℕ) : band q j ∈ Ioc 0 q := by
    unfold band
    exact ⟨by positivity,mul_le_of_le_one_right hq.le
      (pow_le_one₀ (by norm_num) (by norm_num))⟩
  choose a ha he using fun j => r.bands _ (hb j)
  have ht : Tendsto (fun j => 2 * band q j) atTop (𝓝 0) := by
    simpa only [band,mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2⁻¹:ℝ))
        (by norm_num)).const_mul q).const_mul 2
  obtain ⟨n,hn⟩ := (ht.eventually_le_const (rpow_pos_of_pos hh.1 (9/8))).exists
  refine ⟨_,?_,fixed_sweep (D := D) hh.1.le n a ha⟩
  refine mass_of_steps v hm hr hh ?_
  have hi := r.tips _ ⟨mul_pos two_pos (hb n).1,hn⟩
  have hs : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range n,
      Allow (shell x M h d (band q j)) (d*a j) :=
    (eventually_all_finset _).mpr fun j _ => he j
  filter_upwards [r.center,hs,hi,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh.1)] with d hd hs' hi' hp hu
  have hw := (hd.add (Allow.sum (u := fun j => shell x M h d (band q j))
    (w := fun j => d*a j) hs')).add hi'
  rw [mul_add,mul_add,Finset.mul_sum]
  exact hw.mono fun _ hz => split_front v hm hz hh
    ⟨(show 0 < d from hp).le,(show d < h from hu).le⟩ hq n

theorem swept_of_rates (hm : Seamless (planeNet G.net)) (hr : Turns G ξ F Δ)
    (hv : ∀ T, Vacuum (ξ T)) (hc : 0 ≤ C) (hq : q ∈ Ioc (0:ℝ) 1)
    (he : ∀ᶠ T in atTop, ∃ D, ∀ᶠ h in 𝓝[>] (0:ℝ),
      Rates (ξ T) (planeNet G.net) (T ^ (1/(3-Δ))) B C q D h) : Swept G ξ F Δ := by
  refine ⟨B,C,q,hc,hq,?_⟩
  filter_upwards [he] with T hT
  obtain ⟨D,hD⟩ := hT
  refine ⟨D,?_⟩
  filter_upwards [Loop.arc_tendsto.eventually hD,eventually_gt_atTop 0,
    (Loop.arc_tendsto.mono_right nhdsWithin_le_nhds).eventually_lt_const pi_div_two_pos]
      with n hn hp hu
  exact hn.sweep (hv T) hm (hr T) hq.1 ⟨Loop.Lattice.angle_pos hp,hu.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
