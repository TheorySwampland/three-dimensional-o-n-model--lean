module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Price
import Mathlib.Data.PNat.Interval
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One volume allowance covers all comparable flat and tilted periods.
The width threshold is independent of temperature, while the angular
resolution is chosen after the width and temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Band

open Filter StatisticalMechanics
open Equator.Loop.Time
open Light.Slab
open Light.Slab.Band (volume_ratio)
open scoped Matrix.Norms.L2Operator

/-- Pressure bound per site for all the indicated ordinary and tilted tori. -/
structure Price (β : Length.Band) (n r N : ℕ) (a : ℝ) : Prop where
  flat : ∀ (q b d : ℕ+), r ≤ q.val → q.val ≤ N → r ≤ b.val → b.val ≤ N →
    r ≤ d.val → d.val ≤ N → Strip.Flat.Z β n q b d ≤ Real.exp (q.val * (b.val * (d.val * a)))
  tilt : ∀ (k l b : ℕ+), r ≤ k.val → k.val ≤ N → r ≤ l.val → l.val ≤ N →
    r ≤ b.val → b.val ≤ N → Even b.val →
    Strip.Tilt.Z β n k l b ≤ Real.exp (k.val * (2 * (l.val * (b.val * a))))

/-- A single angular resolution suffices for all ordinary and tilted dimensions
between the reference width and the specified upper bound. -/
theorem price (C : ℕ) (hC : 0 < C) :
    ∀ᶠ r in Cylinder.Shape.widths, ∀ (β : Length.Band) (N : ℕ), r.val ≤ N → N ≤ C*r.val →
      ∀ᶠ n in atTop, Price β n r.val N (Strip.Flat.pressure β + r.val/(2*(N:ℝ)^3)) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  filter_upwards [Strip.Flat.bounds (C := (C:ℝ)) (ε := 1/(2*(C:ℝ)^3))
    (by positivity) hC',
    Strip.Tilt.upper (C := (C:ℝ)) (δ := 1/(C:ℝ)^3) (by positivity) hC'] with R hflat htilt
  intro β N hRN hNC
  have hpN : 0 < N := R.pos.trans_le hRN
  have hN' : (0:ℝ) < N := by exact_mod_cast hpN
  have hR' : (0:ℝ) < R.val := by exact_mod_cast R.pos
  have hNC' : (N:ℝ) ≤ (C:ℝ)*R.val := by exact_mod_cast hNC
  let P : ℕ+ := ⟨N, hpN⟩
  let J := Set.Icc R P
  let _ : Finite J := (Set.finite_Icc R P).to_subtype
  have hmax (p : J) : (p.val.val:ℝ) ≤ (C:ℝ)*R.val :=
    (show (p.val.val:ℝ) ≤ N by exact_mod_cast p.property.2).trans hNC'
  have hmin (p : J) : (R.val:ℝ) ≤ p.val.val := by exact_mod_cast p.property.1
  have hlog : ∀ᶠ n in atTop, ∀ q b d : J, Real.log (Strip.Flat.Z β n q.val b.val d.val) ≤
      q.val.val * Strip.Flat.area β b.val d.val + (1/(2*(C:ℝ)^3))*R.val := by
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro b
    apply eventually_all.mpr
    intro d
    exact (hflat β q.val b.val d.val q.property.1 b.property.1 d.property.1
      (hmax q) (hmax b) (hmax d)).mono fun _ h => h.2.2
  filter_upwards [hlog, htilt β] with n hn ht
  constructor
  · intro q b d hq hqN hb hbN hd hdN
    have hq' : q ∈ J := ⟨hq, hqN⟩
    have hb' : b ∈ J := ⟨hb, hbN⟩
    have hd' : d ∈ J := ⟨hd, hdN⟩
    have hl := hn ⟨q, hq'⟩ ⟨b, hb'⟩ ⟨d, hd'⟩
    have hf := volume_ratio hR'.le hN' hC' hNC'
      (hmin ⟨q, hq'⟩) (hmin ⟨b, hb'⟩) (hmin ⟨d, hd'⟩)
    have hbudget : (1/(2*(C:ℝ)^3))*R.val ≤
        (q.val:ℝ)*b.val*d.val*(R.val/(2*(N:ℝ)^3)) := by
      convert mul_le_mul_of_nonneg_right hf (show 0 ≤ (R.val:ℝ)/2 by positivity) using 1 <;>
        field_simp
    rw [← Real.exp_log (Strip.Flat.Z_pos β n q b d)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ q.val * Strip.Flat.area β b d + (1/(2*(C:ℝ)^3))*R.val := hl
      _ ≤ q.val * Strip.Flat.area β b d + (q.val:ℝ)*b.val*d.val*(R.val/(2*(N:ℝ)^3)) :=
        add_le_add_right hbudget _
      _ = _ := by unfold Strip.Flat.area; ring
  · intro k l b hk _ hl hlN hb hbN he
    have hl' : l ∈ J := ⟨hl, hlN⟩
    have hb' : b ∈ J := ⟨hb, hbN⟩
    have hf := volume_ratio hR'.le hN' hC' hNC'
      (show (R.val:ℝ) ≤ R.val from le_rfl) (hmin ⟨l, hl'⟩) (hmin ⟨b, hb'⟩)
    have hbudget : 1/(C:ℝ)^3 ≤
        2*((l.val:ℝ)*b.val*(R.val/(2*(N:ℝ)^3))) := by
      convert hf using 1
      field_simp
    refine (ht k l b hk hl hb (hmax ⟨l, hl'⟩) (hmax ⟨b, hb'⟩) he).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ 2 * Strip.Flat.area β l b + 2*((l.val:ℝ)*b.val*(R.val/(2*(N:ℝ)^3))) :=
        add_le_add_right hbudget _
      _ = _ := by unfold Strip.Flat.area; ring

namespace Price

variable {β : Length.Band} {n r N : ℕ} {a : ℝ}

theorem norm_flat (h : Price β n r N a) (hpos : 0 < r) (b d : ℕ+)
    (hb : r ≤ b.val) (hbN : b.val ≤ N) (hd : r ≤ d.val) (hdN : d.val ≤ N) :
    ‖Strip.Flat.layer β n b d‖ ≤ Real.exp (b.val * (d.val * a)) := by
  let q : ℕ+ := ⟨r, hpos⟩
  have hbound := (Strip.Flat.layer_pow_le β n q b d).trans (h.flat q b d le_rfl (hb.trans hbN) hb hbN hd hdN)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hpos.ne').mp ?_
  rwa [← Real.exp_natCast_mul]

theorem norm_tilt (h : Price β n r N a) (hpos : 0 < r) (l b : ℕ+)
    (hl : r ≤ l.val) (hlN : l.val ≤ N) (hb : r ≤ b.val) (hbN : b.val ≤ N) (he : Even b.val) :
    ‖Strip.Tilt.transfer β n l b‖ ≤ Real.exp (2 * (l.val * (b.val * a))) := by
  let k : ℕ+ := ⟨r, hpos⟩
  have htrace := Spectrum.trace_pow_lower (Strip.Tilt.transfer_pos β n l b) hpos
  rw [show r = k.val by rfl, Strip.Tilt.transfer_trace, Complex.ofReal_re] at htrace
  have hbound := htrace.trans (h.tilt k l b le_rfl (hl.trans hlN) hl hlN hb hbN he)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hpos.ne').mp ?_
  rwa [← Real.exp_natCast_mul]

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Band
end
