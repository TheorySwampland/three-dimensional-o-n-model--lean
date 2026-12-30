module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Glide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import Mathlib.Tactic.Positivity

/-! Pass between moments on finite words and norms of local vectors.
Translations of finite words agree with the corresponding vector translations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Tier (Slim lo)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
    {X Y Z : Hilbert p} {k m n N : ℕ} {d D c C M : ℝ}

theorem Moment.expand {V : Finset Site} {f : (↥V → A) → ℝ}
    (h : Moment (table p hp V) k D f) (hk : 0 < k) :
    NormLE p k D ((Hilbert.tests p).expand V f) := by
  refine ⟨Transport.expand_memLp ..,(pow_le_pow_iff_left₀ lpNorm_nonneg h.nonneg hk.ne').mp ?_⟩
  rw [← word_moment hp V f hk]
  exact h.bound

theorem NormLE.word {V : Finset Site} {f : (↥V → A) → ℝ}
    (h : NormLE p k D ((Hilbert.tests p).expand V f)) (hk : 0 < k) (hp : ∀ S x, 0 < entries p S x) :
    Moment (table p hp V) k D f := by
  refine ⟨lpNorm_nonneg.trans h.2,?_⟩
  rw [word_moment hp V f hk]
  exact pow_le_pow_left₀ lpNorm_nonneg h.2 _

theorem expand_crop (hh : Homogeneous p) {v : Site} (h : StatisticalMechanics.move v (box n) ⊆ box N)
    (g : Word A n → ℝ) :
    (Hilbert.tests p).expand (box N) (g ∘ crop h) =
      translate hh v ((Hilbert.tests p).expand (box n) g) := by
  refine Lp.ext ?_
  have he := Meet.Restart.Layer.translate_ae hh v ((Hilbert.tests p).expand (box n) g)
  refine (Meet.Terminal.evaluate_word p _ _).trans (Filter.EventuallyEq.trans ?_ he.symm)
  exact ((Meet.Restart.Layer.shift_preserves hh v).quasiMeasurePreserving.ae_eq_comp
    (Meet.Terminal.evaluate_word p (box n) g)).symm

section
omit [Fintype A] [MeasurableSingletonClass A]

theorem NormLE.zero (p : Letters A) (k : ℕ) : NormLE p k 0 (0 : Hilbert p) := by
  refine ⟨MemLp.zero.ae_eq (Lp.coeFn_zero ..).symm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),eLpNorm_zero,ENNReal.toReal_zero]

theorem NormLE.mono (hx : NormLE p k D X) (h : D ≤ M) : NormLE p k M X :=
  ⟨hx.1,hx.2.trans h⟩

theorem NormLE.add (hx : NormLE p k D X) (hy : NormLE p k C Y) (hk : 1 ≤ k) :
    NormLE p k (D+C) (X+Y) := lp_add hk hx hy

theorem NormLE.sub (hx : NormLE p k D X) (hy : NormLE p k C Y) (hk : 1 ≤ k) :
    NormLE p k (D+C) (X-Y) := by
  rw [sub_eq_add_neg]
  exact lp_add hk hx (lp_neg hy)

theorem NormLE.reverse (hx : NormLE p k D (X-Y)) : NormLE p k D (Y-X) := by
  rw [← neg_sub]
  exact lp_neg hx

theorem NormLE.chain (hx : NormLE p k D (X-Y)) (hy : NormLE p k C (Y-Z)) (hk : 1 ≤ k) :
    NormLE p k (D+C) (X-Z) := by
  simpa only [sub_add_sub_cancel] using lp_add hk hx hy

theorem NormLE.shift (hx : NormLE p k D X) (hh : Homogeneous p) (v : Site) :
    NormLE p k D (translate hh v X) := Tier.translate_lp hh hx v

end

omit [Fintype A] [MeasurableSingletonClass A] in
theorem NormLE.sum {I : Type} {f : I → Hilbert p} (s : Finset I) (hk : 1 ≤ k)
    (h : ∀ i ∈ s, NormLE p k D (f i)) : NormLE p k (s.card*D) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [sum_empty,card_empty,Nat.cast_zero,zero_mul] using NormLE.zero p k
  | cons i s hi ih =>
    rw [sum_cons,card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact lp_add hk (h i (mem_cons_self _ _)) (ih fun j hj => h j (mem_cons_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
