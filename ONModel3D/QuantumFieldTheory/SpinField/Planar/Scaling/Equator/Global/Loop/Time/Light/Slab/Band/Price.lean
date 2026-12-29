module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Matrix
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Data.PNat.Interval
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common pressure allowance for comparable periodic dimensions -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter StatisticalMechanics
open scoped Matrix.Norms.L2Operator

/-- Pressure bound per site for all the indicated ordinary and tilted tori. -/
structure Price (n r N : ℕ) (a : ℝ) : Prop where
  flat : ∀ (q b d : ℕ+), r ≤ q.val → q.val ≤ N → r ≤ b.val → b.val ≤ N →
    r ≤ d.val → d.val ≤ N → Flat.Z n q b d ≤ Real.exp (q.val * (b.val * (d.val * a)))
  tilt : ∀ (k l b : ℕ+), r ≤ k.val → k.val ≤ N → r ≤ l.val → l.val ≤ N →
    r ≤ b.val → b.val ≤ N → Even b.val →
    Tilt.Z n k l b ≤ Real.exp (k.val * (2 * (l.val * (b.val * a))))

private theorem volume_ratio {r N C x y z : ℝ} (hr : 0 ≤ r) (hN : 0 < N) (hC : 0 < C)
    (hNC : N ≤ C*r) (hx : r ≤ x) (hy : r ≤ y) (hz : r ≤ z) :
    1/C^3 ≤ x*y*z/N^3 := by
  have hx₀ := hr.trans hx
  have hy₀ := hr.trans hy
  rw [div_le_div_iff₀ (pow_pos hC _) (pow_pos hN _), one_mul]
  calc
    N^3 ≤ (C*r)^3 := pow_le_pow_left₀ hN.le hNC _
    _ = r*r*r*C^3 := by ring
    _ ≤ x*y*z*C^3 := by gcongr

/-- A single angular resolution suffices for all ordinary and tilted dimensions
between the reference width and the specified upper bound. -/
theorem price (C : ℕ) (hC : 0 < C) :
    ∀ᶠ r in Cylinder.Shape.widths, ∀ N : ℕ, r.val ≤ N → N ≤ C*r.val →
      ∀ᶠ n in atTop, Price n r.val N (Flat.pressure + r.val/(2*(N:ℝ)^3)) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  filter_upwards [Flat.critical_bounds (C := (C:ℝ)) (ε := 1/(2*(C:ℝ)^3))
    (by positivity) hC',
    Tilt.critical_upper (C := (C:ℝ)) (δ := 1/(C:ℝ)^3) (by positivity) hC'] with R hflat htilt
  intro N hRN hNC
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
  have hlog : ∀ᶠ n in atTop, ∀ q b d : J, Real.log (Flat.Z n q.val b.val d.val) ≤
      q.val.val * Flat.area b.val d.val + (1/(2*(C:ℝ)^3))*R.val := by
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro b
    apply eventually_all.mpr
    intro d
    exact (hflat q.val b.val d.val q.property.1 b.property.1 d.property.1
      (hmax q) (hmax b) (hmax d)).mono fun _ h => h.2.2
  filter_upwards [hlog, htilt] with n hn ht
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
    rw [← Real.exp_log (Flat.Z_pos n q b d)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ q.val * Flat.area b d + (1/(2*(C:ℝ)^3))*R.val := hl
      _ ≤ q.val * Flat.area b d + (q.val:ℝ)*b.val*d.val*(R.val/(2*(N:ℝ)^3)) :=
        add_le_add_right hbudget _
      _ = _ := by unfold Flat.area; ring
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
      _ ≤ 2 * Flat.area l b + 2*((l.val:ℝ)*b.val*(R.val/(2*(N:ℝ)^3))) :=
        add_le_add_right hbudget _
      _ = _ := by unfold Flat.area; ring

namespace Price

variable {n r N : ℕ} {a : ℝ}

theorem norm_flat (h : Price n r N a) (hpos : 0 < r) (b d : ℕ+)
    (hb : r ≤ b.val) (hbN : b.val ≤ N) (hd : r ≤ d.val) (hdN : d.val ≤ N) :
    ‖Flat.layer n b d‖ ≤ Real.exp (b.val * (d.val * a)) := by
  let q : ℕ+ := ⟨r, hpos⟩
  have hbound := (Flat.layer_pow_le n q b d).trans (h.flat q b d le_rfl (hb.trans hbN) hb hbN hd hdN)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hpos.ne').mp ?_
  rwa [← Real.exp_natCast_mul]

theorem norm_tilt (h : Price n r N a) (hpos : 0 < r) (l b : ℕ+)
    (hl : r ≤ l.val) (hlN : l.val ≤ N) (hb : r ≤ b.val) (hbN : b.val ≤ N) (he : Even b.val) :
    ‖Tilt.transfer n l b‖ ≤ Real.exp (2 * (l.val * (b.val * a))) := by
  let k : ℕ+ := ⟨r, hpos⟩
  have htrace := Spectrum.trace_pow_lower (Tilt.transfer_pos n l b) hpos
  rw [show r = k.val by rfl, Tilt.transfer_trace, Complex.ofReal_re] at htrace
  have hbound := htrace.trans (h.tilt k l b le_rfl (hl.trans hlN) hl hlN hb hbN he)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hpos.ne').mp ?_
  rwa [← Real.exp_natCast_mul]

/-- For the slab scales, the common pressure allowance costs at most one
order parameter on an ordinary doubled box. -/
theorem at_scale (H D : ℕ) (hH : 0 < H) (hD : 0 < D) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ m : ℕ, 2*m ≤ R.val → R.val ≤ D*m →
      let L := 64*H*R.val
      ∀ᶠ n in atTop, ∃ a : ℝ, Price n (2*m) (16*L) a ∧
        (8*(L:ℝ))^3*a ≤ (8*(L:ℝ))^3*Flat.pressure + m := by
  let C := 1024*H*D
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (Cylinder.Shape.eventually_width.mp (price C (by dsimp [C]; positivity)))
  let R₁ : ℕ+ := ⟨D*R₀.val, Nat.mul_pos hD R₀.pos⟩
  filter_upwards [(eventually_ge_atTop R₁).filter_mono Cylinder.Shape.widths_le] with R hR
  intro m hm hRm L
  have hm₀ : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hRm
  let r : ℕ+ := ⟨2*m, by positivity⟩
  have hlarge : R₀.val ≤ m := Nat.le_of_mul_le_mul_left
    ((show D*R₀.val ≤ R.val from hR).trans hRm) hD
  have hbase : R₀ ≤ r := hlarge.trans (by dsimp [r]; omega)
  have heven : Even r.val := ⟨m, two_mul m⟩
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hRL : R.val ≤ L := by
    dsimp [L]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hlow : r.val ≤ 16*L := (hm.trans hRL).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hhigh : 16*L ≤ C*r.val := by
    calc
      _ = 1024*H*R.val := by dsimp [L]; ring
      _ ≤ (1024*H)*(D*m) := Nat.mul_le_mul_left _ hRm
      _ = C*m := by dsimp [C]; ring
      _ ≤ C*r.val := Nat.mul_le_mul_left _ (by dsimp [r]; omega)
  filter_upwards [hR₀ r hbase heven (16*L) hlow hhigh] with n hn
  refine ⟨Flat.pressure + r.val/(2*((16*L:ℕ):ℝ)^3), hn, ?_⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast hLpos
  have hcost : (8*(L:ℝ))^3 * (r.val/(2*((16*L:ℕ):ℝ)^3)) = (m:ℝ)/8 := by
    change (8*(L:ℝ))^3 * (((2*m:ℕ):ℝ)/(2*((16*L:ℕ):ℝ)^3)) = _
    push_cast
    field_simp
    ring
  rw [mul_add, hcost]
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
