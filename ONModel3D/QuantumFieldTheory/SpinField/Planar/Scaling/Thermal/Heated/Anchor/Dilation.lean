module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Order

/-! Squeezing in the spatial multiplier identifies every positive
dose from the tested one. The convergence used here is purely spatial,
so there is no assumption about continuity in the thermal parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Collision Filter Heat NonGaussian QFTInfra.Foundation
open Reheat (profile)
open Equator.Rigid.Reflect (channel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t q η δ Δ e r : ℝ}
    {u v w : ℕ → ℕ} {P Q R V : FieldLaw 2} {n : ℕ} {X : Config 2 n}

theorem cosine (P : FieldLaw 2) (l : Fin n → Bool) (hX : Function.Injective X) :
    channel (Equator.Magnetic.kernel P) l X = Sign.cosine P l X := by
  simp only [channel,Sign.cosine,Equator.Magnetic.kernel,ite_eq_left hX]
  rfl

namespace Single

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : Equator.Rigid.Growth ν η)
    (hb : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hs : Reheat.Strict (profile P) δ) (ha : Single h)

include hν hp hg hb hd ht hs ha

theorem dilation (hq : 0 < q) (h' : HeatedLimit ν S p (Unit.T ν) q v Q R)
    (hr : 0 < r) (he : q * r ^ (3-e) = t) (l : Fin n → Bool) (hX : Function.Injective X) :
    Sign.cosine P l X = r ^ (Δ*n) * Sign.cosine R l (r • X) := by
  have hT := hb.tendsto_T hν hp
  have hd' : 0 < 3-e := by
    have hh := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith only [hh]
  have hi : Function.Injective (r • X) := fun _ _ hx => hX (smul_right_injective _ hr.ne' hx)
  have hc := Sign.cosine_continuousAt hν hS hp h' hT hq.le l hi
  have hf : Tendsto (fun s : ℝ => s ^ (Δ*n) * Sign.cosine R l (s • X))
      (𝓝 r) (𝓝 (r ^ (Δ*n) * Sign.cosine R l (r • X))) :=
    (Real.continuousAt_rpow_const r _ (.inl hr.ne')).tendsto.mul
      (hc.tendsto.comp (tendsto_id.smul_const X))
  have ho := fun {s : ℝ} (hs' : 0 < s) =>
    ha.compare hν hS hp hg hb hd ht h hs hq h' l hX hs'
  apply le_antisymm
  · refine ge_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Iio r))) ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with s hs'
    exact (ho hs'.1).1 ((mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs'.1.le hs'.2 hd') hq).trans_eq he)
  refine le_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Ioi r))) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hlt : r < s := hs'
  exact (ho (hr.trans hlt)).2 (he.symm.trans_lt (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hr.le hlt hd') hq))

theorem channels (hq : 0 < q) (h' : HeatedLimit ν S p (Unit.T ν) q v Q R)
    (h'' : HeatedLimit ν S p (Unit.T ν) q w Q V)
    (l : Fin n → Bool) (hX : Function.Injective X) :
    channel (Equator.Magnetic.kernel R) l X = channel (Equator.Magnetic.kernel V) l X := by
  have hd' : 0 < 3-e := by
    have hh := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith only [hh]
  let r := (t/q) ^ (3-e)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos ht hq) _
  have he : q * r ^ (3-e) = t := by
    unfold r
    rw [Real.rpow_inv_rpow (div_pos ht hq).le hd'.ne',mul_div_cancel₀ _ hq.ne']
  have hi : Function.Injective (r⁻¹ • X) :=
    fun _ _ hx => hX (smul_right_injective _ (inv_pos.mpr hr).ne' hx)
  have h₀ := ha.dilation hν hS hp hg hb hd ht h hs hq h' hr he l hi
  have h₁ := ha.dilation hν hS hp hg hb hd ht h hs hq h'' hr he l hi
  rw [smul_inv_smul₀ hr.ne'] at h₀ h₁
  rw [cosine R l hX,cosine V l hX]
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr _).ne' (h₀.symm.trans h₁)

theorem consistent : Consistent ν S p Q := by
  intro q hq v w R V h' h''
  have hT := hb.tendsto_T hν hp
  have ha' := tracks hS hT hq.le h' hν hp
  have hb' := tracks hS hT hq.le h'' hν hp
  apply eq hν hS hp hg hT hq.le h' h''
  intro n _ _ l x hx
  rw [ha'.real l hx,hb'.real l hx]
  exact Finset.sum_congr rfl fun b _ =>
    congrArg (_ * ·) (ha.channels hν hS hp hg hb hd ht h hs hq h' h'' b hx)

end Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
