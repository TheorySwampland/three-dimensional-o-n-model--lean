module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Finite.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each fixed prediction increment needs a moment bound only eventually.
Positivity of the limiting words suffices for simultaneous compactness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

variable {ι : Type*} {l : Filter ι} {q : ι → Table A} {Y : ι → LocalArray A}

def Moments (l : Filter ι) (q : ι → Table A) (Y : ι → LocalArray A)
    (k : ℕ) (d D : ℝ) : Prop :=
  ∀ (v : Site) (r : ℕ), ∀ᶠ i in l, ∑ x, q i v r x * |Y i v r x|^k ≤ (D*exp (-(d*r)))^k

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem Arrives.extract (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ l)
    (hq : Arrives l q p) (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k)
    (hm : Moments l q Y k d D) :
    ∃ F : LocalArray A, ∀ v r x, Tendsto (fun i => Y i v r x) (u : Filter ι) (𝓝 (F v r x)) := by
  have hx (v : Site) (r : ℕ) (x : Word A r) :
      ∃ a, Tendsto (fun i => Y i v r x) (u : Filter ι) (𝓝 a) := by
    let c := entries p (box r) x / 2
    have hc : 0 < c := half_pos (hp _ _)
    let B := max 1 ((D*exp (-(d*r)))^k / c)
    have hB : 1 ≤ B := le_max_left _ _
    have hn : ∀ᶠ i in l, ∀ z, 0 < q i v r z :=
      eventually_all.mpr fun z => (hq v r z).eventually_const_lt (hp _ _)
    have hb : ∀ᶠ i in (u : Filter ι), Y i v r x ∈ Set.Icc (-B) B := by
      apply Eventually.filter_mono hu
      filter_upwards [hm v r,hn,(hq v r x).eventually_const_lt (half_lt_self (hp _ x))]
        with i hi hi' hc'
      rw [Set.mem_Icc,← abs_le]
      apply le_of_pow_le_pow_left₀ hk.ne' (zero_le_one.trans hB)
      refine le_trans ?_ (le_self_pow₀ hB hk.ne')
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hc,mul_comm]
      refine (mul_le_mul_of_nonneg_right hc'.le (by positivity)).trans ?_
      exact (single_le_sum (f := fun z => q i v r z * |Y i v r z|^k)
        (fun z _ => mul_nonneg (hi' z).le (by positivity)) (mem_univ x)).trans hi
    obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds
      (u.map fun i => Y i v r x) (le_principal_iff.mpr hb)
    exact ⟨a,ha⟩
  choose F hF using hx
  exact ⟨F,hF⟩

omit [Nonempty A] in
theorem Arrives.tail [l.NeBot] (hq : Arrives l q p) (hp : ∀ S x, 0 < entries p S x)
    (hk : 0 < k) (hd : 0 < d) (hD : 0 ≤ D) (hm : Moments l q Y k d D)
    (hy : ∀ v r x, Tendsto (fun i => Y i v r x) l (𝓝 (F v r x))) (v : Site) :
    Decays p k (d/2) (D*(1-exp (-(d/2)))⁻¹) (F v) := by
  have hr : exp (-(d/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])
  have hb (r : ℕ) : exp (d/2*(r:ℝ))*layer_size p k (F v) r ≤ D*exp (-(d/2))^r := by
    have hl : layer_size p k (F v) r ≤ D*exp (-(d*r)) := by
      apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
      have h := word_moment hp (box r) (F v r) hk
      change (∑ x, entries p (box r) x * |F v r x|^k) = layer_size p k (F v) r ^ k at h
      rw [← h]
      exact le_of_tendsto (tendsto_finsetSum _ fun x _ =>
        (hq v r x).mul ((hy v r x).abs.pow k)) (hm v r)
    refine (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add,← Real.exp_natCast_mul]
    congr 2
    ring
  have hs : Summable fun r : ℕ => D*exp (-(d/2))^r :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left D
  have hn (r : ℕ) : 0 ≤ exp (d/2*(r:ℝ))*layer_size p k (F v) r :=
    mul_nonneg (Real.exp_pos _).le lpNorm_nonneg
  have hh := Summable.of_nonneg_of_le hn hb hs
  refine ⟨hh,(hh.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le hr]

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
