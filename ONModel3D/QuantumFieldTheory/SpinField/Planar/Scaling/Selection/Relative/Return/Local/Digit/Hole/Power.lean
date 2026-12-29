module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Dual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Decay.Tail

/-! The shifted physical pairing controls the full finite moment of
a letter reverse power. Choosing the integer annular scale gives the
distance exponent without changing the spectral cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Stress
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (beyond fraction)
open Letter.Period.Local (early)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Insertion.Radial (Band)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Planar.Recovery.Strong.Magnetic (info info_mono)
open Meet.Restart.Layer (shiftMap shiftMap_apply translate_norm supported_regular)
open LocalTest (regular reverse)
open scoped Classical ENNReal RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ B : ℝ} {m p : ℕ} (v : Model Q Δ m A)

private def column (n : ℕ) (f : (↥(box n) → A) → ℝ) : regular v.fixed :=
  ⟨(Hilbert.tests v.q).expand (box n) f,supported_regular v.fixed (N := n+1)
    ((source v.fixed).localize_expand (T := box n) (Finset.Subset.refl _) f)⟩

theorem translated_steps (R : Spacing) (hB : 0 ≤ B) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ (s n k t : ℕ) (z : Site) (D : ℝ), 1 ≤ s →
      (Model.ball n).val / (width k:ℝ) ≤ R.val →
      (width k:ℝ) * ((width m:ℝ)^t*R.val) ≤ D/2 →
      (∃ l < s, ∀ y : Site, ‖y-z‖ ≤ D → digit m l y = 0) →
      ∀ f : (↥(box n) → A) → ℝ,
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      let X := (Hilbert.tests v.q).expand (box n) f
      lpNorm ((step v.fixed ^ s) (Meet.Restart.Layer.translate v.homogeneous z X)) p v.q.toMeasure ≤
        C * (((fraction m).val^B)^t * lpNorm X p v.q.toMeasure) := by
  obtain ⟨C,hC,h⟩ := shifted_pair v R hB hp
  refine ⟨C,hC,?_⟩
  intro s n k t z D hs hn hD hole f hf X
  let Y := ((reverse v.estimates)^s) (shiftMap v.fixed v.homogeneous z (column v n f))
  have hY : Y.val = (step v.fixed ^ s) (Meet.Restart.Layer.translate v.homogeneous z X) := by
    dsimp only [Y]
    rw [reverse_power_val,shiftMap_apply]
    rfl
  have hk : (0:ℝ) < width k := by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos k
  have hw : (1:ℝ) ≤ width m := one_le_two.trans v.wide.le
  have he := (div_le_iff₀ hk).mp hn
  have hfit : (n:ℝ) ≤ D := by
    have hpow : 1 ≤ (width m:ℝ)^t := one_le_pow₀ hw
    have hh : R.val * width k ≤ width k * ((width m:ℝ)^t*R.val) := by
      rw [mul_comm R.val]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left R.property.le hpow) hk.le
    change 2*((n:ℝ)+1) ≤ _ at he
    linarith only [he.trans (hh.trans hD),Nat.cast_nonneg (α := ℝ) n]
  have hnon : 0 ≤ D := (Nat.cast_nonneg _).trans hfit
  have hcost : 0 ≤ C * (((fraction m).val^B)^t * lpNorm X p v.q.toMeasure) :=
    mul_nonneg (zero_le_one.trans hC)
      (mul_nonneg (pow_nonneg (Real.rpow_nonneg (fraction m).property.le _) _) lpNorm_nonneg)
  rw [← hY]
  refine norm_of_pair hp hcost Y (fun T g q hpq => ?_)
  obtain ⟨Z,hm,hbound,hLp,hpair⟩ := translated_prediction v hs z hnon hfit hole f g
  have hm' : Measurable[info (beyond (embed z) ((width k:ℝ) * ((width m:ℝ)^t*R.val)))] Z :=
    hm.mono (info_mono fun _ hy => hD.trans hy) le_rfl
  rw [hY,hpair]
  refine (h n k t f hf hn (embed z) Z hm' hbound q hpq).trans ?_
  exact mul_le_mul_of_nonneg_left (hLp _ (ENNReal.one_le_ofReal.mpr hpq.symm.lt.le)
    ENNReal.ofReal_ne_top) hcost

theorem translated_moment (hB : 0 ≤ B) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ (s n : ℕ) (z : Site) (D : ℝ), 1 ≤ s → 0 < D →
      (∃ l < s, ∀ y : Site, ‖y-z‖ ≤ D → digit m l y = 0) →
      ∀ f : (↥(box n) → A) → ℝ,
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      let X := (Hilbert.tests v.q).expand (box n) f
      lpNorm ((step v.fixed ^ s) (Meet.Restart.Layer.translate v.homogeneous z X)) p v.q.toMeasure ≤
        C * ((8*(width m:ℝ)*((n:ℝ)+1)/D)^B * lpNorm X p v.q.toMeasure) := by
  let R : Spacing := ⟨1/4,by norm_num⟩
  obtain ⟨C,hC,h⟩ := translated_steps v R hB hp
  refine ⟨C,hC,?_⟩
  intro s n z D hs hD hole f hf X
  let b := (width m:ℝ)
  let k := 4*(n+1)
  let w := (width k:ℝ)
  let S := 2*D/w
  have hb : 1 < b := one_lt_two.trans v.wide
  have hb' : 0 < b := zero_lt_one.trans hb
  have hw : 0 < w := by
    change 0 < (width k:ℝ)
    exact_mod_cast Block.width_pos k
  have hw_eq : w = 8*((n:ℝ)+1)+1 := by
    dsimp only [w,k,width]
    push_cast
    ring
  have hw_le : w/2 ≤ 8*((n:ℝ)+1) := by
    rw [hw_eq]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  by_cases hS : 1 ≤ S
  · obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near hS hb
    have hball : (Model.ball n).val / (width k:ℝ) ≤ R.val := by
      change 2*((n:ℝ)+1)/w ≤ 1/4
      apply (div_le_iff₀ hw).mpr
      rw [hw_eq]
      linarith
    have hstep : (width k:ℝ) * ((width m:ℝ)^t * R.val) ≤ D/2 := by
      have hh := (le_div_iff₀ hw).mp ht
      change w * (b^t*(1/4)) ≤ D/2
      linarith only [hh]
    refine (h s n k t z D hs hball hstep hole f hf).trans ?_
    have ht_le : D ≤ (w/2)*(b^t*b) := by
      rw [show b^t*b = b^(t+1) by rw [pow_succ]]
      have hh := (div_lt_iff₀ hw).mp ht'
      linarith only [hh]
    have hbase : (b^t)⁻¹ ≤ 8*b*((n:ℝ)+1)/D := by
      apply (le_div_iff₀ hD).mpr
      calc
        _ ≤ (b^t)⁻¹*((w/2)*(b^t*b)) := mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = (w/2)*(((b^t)⁻¹*b^t)*b) := by ring
        _ = w/2*b := by rw [inv_mul_cancel₀ (pow_ne_zero _ hb'.ne'),one_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hw_le hb'.le).trans_eq (by ring)
    have hrate : ((fraction m).val^B)^t ≤ (8*b*((n:ℝ)+1)/D)^B := by
      change (b⁻¹^B)^t ≤ _
      rw [← Real.rpow_mul_natCast (inv_nonneg.mpr hb'.le),mul_comm B,
        Real.rpow_natCast_mul (inv_nonneg.mpr hb'.le),inv_pow]
      exact Real.rpow_le_rpow (by positivity) hbase hB
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrate lpNorm_nonneg)
      (zero_le_one.trans hC)
  · let Y := shiftMap v.fixed v.homogeneous z (column v n f)
    have he := early v.estimates (p := p) (by omega : 1 ≤ p) Y s
    rw [reverse_power_val,show Y.val = Meet.Restart.Layer.translate v.homogeneous z X from rfl,
      translate_norm v.homogeneous z X p] at he
    have hbase : 1 ≤ 8*b*((n:ℝ)+1)/D := by
      have hsmall := (div_lt_iff₀ hw).mp (lt_of_not_ge hS)
      apply (one_le_div hD).mpr
      have hwide : 8*((n:ℝ)+1) ≤ 8*b*((n:ℝ)+1) := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_right (by positivity) hb.le
      linarith only [hsmall,hw_le,hwide]
    exact he.trans ((le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_rpow hbase hB)).trans
      (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (by positivity) _) lpNorm_nonneg) hC))

theorem origin_moment (hB : 0 ≤ B) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ (s n : ℕ) (f : (↥(box n) → A) → ℝ),
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      let X := (Hilbert.tests v.q).expand (box n) f
      lpNorm ((step v.fixed ^ s) X) p v.q.toMeasure ≤
        C * ((32*(width m:ℝ)^2*((n:ℝ)+1)/(width m:ℝ)^s)^B * lpNorm X p v.q.toMeasure) := by
  obtain ⟨C,hC,h⟩ := translated_moment v hB hp
  refine ⟨C,hC,?_⟩
  have hwide : (1:ℝ) ≤ width m := one_le_two.trans v.wide.le
  have hb : (0:ℝ) < width m := zero_lt_one.trans_le hwide
  intro s n f hf X
  cases s with
  | zero =>
    simp only [pow_zero,one_apply_eq_self,div_one]
    have he : 1 ≤ (32*(width m:ℝ)^2*((n:ℝ)+1))^B := by
      apply Real.one_le_rpow _ hB
      exact (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hwide))
        (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    exact (le_mul_of_one_le_left lpNorm_nonneg he).trans (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (by positivity) _) lpNorm_nonneg) hC)
  | succ s =>
    let D := (width m:ℝ)^s/4
    have hpos : 0 < D := div_pos (pow_pos hb _) (by norm_num)
    have hz : ∃ l < s+1, ∀ y : Site, ‖y-0‖ ≤ D → digit m l y = 0 := by
      refine ⟨s,Nat.lt_succ_self _,fun y hy => ?_⟩
      have hW := congrArg (fun a : ℕ => (a:ℝ)) (width_radius m s)
      have hw : (width (radius m s):ℝ) = 2*(radius m s:ℝ)+1 := by simp [width]
      rw [hw,Nat.cast_pow] at hW
      have hy' : ‖y‖ < (radius m s:ℝ)+1 := by
        rw [sub_zero] at hy
        change ‖y‖ ≤ (width m:ℝ)^s/4 at hy
        linarith only [hW,hy,Nat.cast_nonneg (α := ℝ) (radius m s)]
      have ha : ancestor m s y = 0 := by
        rw [ancestor_index]
        apply Block.mem_tile.mp
        rw [Block.tile,Block.center,smul_zero,add_zero,Block.mem_move_box,sub_zero]
        exact Block.norm_discrete hy'
      have he := digit_at_ancestor m s 0 y
      rw [zero_add,ha,digit_zero] at he
      exact he
    have hnorm := h (s+1) n 0 D (by omega) hpos hz f hf
    simp only [Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] at hnorm
    have he : 8*(width m:ℝ)*((n:ℝ)+1)/D =
        32*(width m:ℝ)^2*((n:ℝ)+1)/(width m:ℝ)^(s+1) := by
      dsimp only [D]
      rw [pow_succ]
      field_simp [hb.ne']
      ring
    simpa only [he] using hnorm

theorem common_moment (hB : 0 ≤ B) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ k : ℕ, ∀ {q : ℕ} (x : Fin q → Site),
      ∃ a ∈ box (radius m k), ∀ (i : Fin q) (start s : ℕ), start+s ≤ k → 2*q+2 ≤ s →
      ∀ (n : ℕ) (f : (↥(box n) → A) → ℝ),
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      let X := (Hilbert.tests v.q).expand (box n) f
      lpNorm (realSegment v (ancestor m start (x i+a)) s X) p v.q.toMeasure ≤
        C * ((8*(width m:ℝ)*((n:ℝ)+1)/clearance m (2*q+2) s)^B *
          lpNorm X p v.q.toMeasure) := by
  obtain ⟨C,hC,h⟩ := translated_moment v hB hp
  refine ⟨C,hC,fun k q x => ?_⟩
  have hm : 1 ≤ m := by
    have hw : 2 < (width m:ℝ) := v.wide
    by_contra! h
    have hz : m = 0 := by omega
    norm_num [hz,width] at hw
  obtain ⟨a,ha,ha'⟩ := common_segment hm k x
  refine ⟨a,ha,fun i start s hs hL n f hf => ?_⟩
  dsimp only
  rw [realSegment_eq]
  exact h s n _ _ (by omega) (clearance_pos ..) (ha' i start s hs hL).2 f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
