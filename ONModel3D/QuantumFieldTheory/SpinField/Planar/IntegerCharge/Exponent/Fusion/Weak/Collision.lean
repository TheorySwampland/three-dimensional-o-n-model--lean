module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Book
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law

/-! The inner pair tends to the origin, leaving a uniform positive
distance to both outer legs. Cancel its dilation in the two-width
bound before taking the limit at a same-sign collision. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter QFTInfra.Foundation
open Estimate (Pair Clear Book width green)
open Quad (d d_pos d_cont d_nonneg d_self d_scale)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {ι : Type*} {l : Filter ι} {X Y : ι → Pair} {a : ι → ℝ} {P Q : Pair}

theorem away (ha : Tendsto a l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 P))
    (hy : Tendsto Y l (𝓝 Q)) (h₁ : Q.1 ≠ 0) (h₂ : Q.2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, Clear r (a i • X i) (Y i) := by
  have ht : Tendsto (fun i => a i • X i) l (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_nhds_of_tendsto_nhdsWithin ha).smul hx
  obtain ⟨r, hr, hd⟩ := exists_between (lt_min (d_pos h₁.symm) (d_pos h₂.symm))
  obtain ⟨h₁', h₂'⟩ := lt_min_iff.mp hd
  have sep {f g : ι → Point 2} {u : Point 2}
      (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 u)) (hu : r < d 0 u) :
      ∀ᶠ i in l, r ≤ d (f i) (g i) :=
    (((d_cont.tendsto (0,u)).comp (hf.prodMk_nhds hg)).eventually_const_lt hu).mono
      fun _ hi => hi.le
  refine ⟨r, hr, ?_⟩
  exact (sep ht.fst_nhds hy.fst_nhds h₁').and
    ((sep ht.fst_nhds hy.snd_nhds h₂').and
      ((sep ht.snd_nhds hy.fst_nhds h₁').and (sep ht.snd_nhds hy.snd_nhds h₂')))

private theorem normalized_bound {r s C : ℝ} (hb : Book ν z Δ α C)
    (hs : 0 < s) (hr : 0 < r) (hc : Clear r (s • P) Q) :
    Ordered.m ν z α s P Q ≤ C * (green Δ r)^2 * (width P/r)^α * (width Q/r)^α := by
  have hw : width (s • P) = s * width P := d_scale s hs P.1 P.2
  rw [Ordered.m, Real.rpow_neg hs.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hs α)]
  refine (hb.double hr hc).trans_eq ?_
  rw [hw, mul_div_assoc s, Real.mul_rpow hs.le
    (div_nonneg (show 0 ≤ width P from d_nonneg ..) hr.le)]
  ring

theorem near_zero (h : Quad.Data ν S z μ Δ α) (ha : Tendsto a l (𝓝[>] 0))
    (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q))
    (h₁ : Q.1 ≠ 0) (h₂ : Q.2 ≠ 0) (hc : P.1 = P.2 ∨ Q.1 = Q.2) :
    Tendsto (fun i => Ordered.m ν z α (a i) (X i) (Y i)) l (𝓝 0) := by
  obtain ⟨r, hr, he⟩ := away ha hx hy h₁ h₂
  obtain ⟨C, hb⟩ := Estimate.book h
  have hw {V : ι → Pair} {T : Pair} (hv : Tendsto V l (𝓝 T)) :
      Tendsto (fun i => (width (V i)/r)^α) l (𝓝 ((width T/r)^α)) :=
    (((d_cont.tendsto T).comp hv).div_const r).rpow_const (Or.inr h.pos.le)
  have ht := ((hw hx).const_mul (C * (green Δ r)^2)).mul (hw hy)
  have hz : C * (green Δ r)^2 * (width P/r)^α * (width Q/r)^α = 0 := by
    rcases hc with hp | hq
    · rw [width, hp, d_self, zero_div, Real.zero_rpow h.pos.ne', mul_zero, zero_mul]
    · rw [width, width, hq, d_self, zero_div, Real.zero_rpow h.pos.ne', mul_zero]
  rw [hz] at ht
  have hp : ∀ᶠ i in l, 0 < a i := (tendsto_nhdsWithin_iff.mp ha).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hp, he] with i hi hi'
    exact mul_nonneg (Real.rpow_nonneg hi.le _) (Quad.nonneg h (hi'.cross hr))
  · filter_upwards [hp, he] with i hi hi'
    exact normalized_bound hb hi hr hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
