module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Size.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay

/-! The shifted spatial tail and the high-band moment bound apply to
the same terminal output. The gap absorbs the time polynomial before
summing over the corrected spatial pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open LocalTest (regular reverse regular_moment)
open Meet.Restart.Layer (shiftMap shiftMap_apply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

def segmentMap (s : ℕ) (z : Site) : Module.End ℝ (regular v.fixed) :=
  ((reverse v.estimates)^s).comp (shiftMap v.fixed v.homogeneous z)

theorem segmentMap_val (s : ℕ) (z : Site) (x : regular v.fixed) :
    (segmentMap v s z x).val =
      (step v.fixed ^ s) (Meet.Restart.Layer.translate v.homogeneous z x.val) := by
  rw [segmentMap,LinearMap.comp_apply,reverse_power_val,shiftMap_apply]

def FitsSegment (m L s : ℕ) (z : Site) : Prop :=
  z ∈ box (radius m s) ∧
    ∃ l < s, ∀ y : Site, ‖y-z‖ ≤ clearance m L s → digit m l y = 0

theorem localized_size (hspace : ShiftedTail v) {T : ℝ} (hT : 3 ≤ T)
    (L k p : ℕ) (hp : 2 ≤ p) :
    ∃ a : ℕ, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (s n : ℕ) (z : Site), FitsSegment m L s z →
      ∀ x : regular v.fixed, Localized n x → Band.readings v T x = 0 →
        Moment.size v.fixed k p (segmentMap v s z x).val ≤
          C * (((width m:ℝ)^(-T))*ρ)^s *
            (Orbit.weight a n * lpNorm x.val (↑(2*p:ℕ)) v.q.toMeasure) := by
  obtain ⟨α,hα,hcut⟩ := cutoff_gap v.system T
  have hα' : 0 ≤ α := (by norm_num : (0:ℝ) ≤ 3).trans (hT.trans hα.1.le)
  obtain ⟨D,hD,h⟩ := translated_moment (p := 2*p) v hα' (by omega)
  obtain ⟨H,r,C,hr,hr',hC,hspace⟩ := hspace
  obtain ⟨a,ha⟩ := exists_nat_ge α
  let b := (width m:ℝ)
  let E := 32*b^(L+1)
  let decayRate := b^(-α)
  let ρ := b^((T-α)/2)
  have hb : 1 < b := one_lt_two.trans v.wide
  have hb' : 0 < b := zero_lt_one.trans hb
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hdecayRate : 0 < decayRate := Real.rpow_pos_of_pos hb' _
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hb' _
  have hρ' : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb
    (div_neg_of_neg_of_pos (sub_neg.mpr hα.1) two_pos)
  have hρω : decayRate = (b^(-T)*ρ)*ρ := by
    dsimp only [decayRate,ρ]
    rw [← Real.rpow_add hb',← Real.rpow_add hb']
    congr 1
    ring
  let D₀ := D*E^α
  have hD₀ : 0 ≤ D₀ := mul_nonneg (zero_le_one.trans hD) (Real.rpow_nonneg hE _)
  obtain ⟨U,r',hs,hs',hU⟩ := slope (D := 1) (r := r) (ρ := decayRate)
    (by norm_num) hr hr' hdecayRate (by omega : 1 ≤ p)
  let Z := ∑' j, Orbit.weight (k+1) j * r'^j
  let G := Orbit.weight (k+1) H * Orbit.weight (k+1) U + Z
  let W := ∑' s, Orbit.weight (k+1) s * ρ^s
  have hZ : 0 ≤ Z := Orbit.sum_nonneg hs k
  have hG : 0 ≤ G := add_nonneg (mul_nonneg (zero_le_one.trans (weight_one ..))
    (zero_le_one.trans (weight_one ..))) hZ
  have hW : 0 ≤ W := tsum_nonneg fun s =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) (pow_nonneg hρ.le _)
  let j := 3*(k+1)
  let C₀ := (G*(2*D₀+C)) * (2:ℝ)^j * W
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨j+a,C₀,ρ,hC₀,hρ,hρ',?_⟩
  intro s n z hz x hx hx₀
  have hs₀ : 1 ≤ s := by obtain ⟨i,hi,_⟩ := hz.2; omega
  let D' := clearance m L s
  let X := Orbit.weight a n * lpNorm x.val (↑(2*p:ℕ)) v.q.toMeasure
  let Y := segmentMap v s z x
  have hX : 0 ≤ X := mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg
  have hnx : ‖x.val‖ ≤ X :=
    (Moment.two_le (by omega) (regular_moment x (2*p))).trans
      (le_mul_of_one_le_left lpNorm_nonneg (weight_one ..))
  have hcub : cubes.box n ⊆ box n := cubes.increase (Nat.le_succ n)
  let f₀ := fun y => (source v.fixed).average (cubes.box n) y x.val
  let f := f₀ ∘ Meet.Reading.project hcub
  have hf : x.val = (Hilbert.tests v.q).expand (box n) f := by
    dsimp only [f]
    rw [← (Hilbert.tests v.q).expand_refine hcub]
    exact hx.symm.trans ((source v.fixed).localize_apply _ _)
  have hread : (v.cylinder f).read v.system ∈ (Band.cut Q Δ α)ᗮ := by
    rw [show Band.cut Q Δ α = Band.cut Q Δ T from hcut]
    exact Band.readings_high v T hf hx₀
  have hm := h s n z D' hs₀ (clearance_pos ..) hz.2 f hread
  simp only [← hf] at hm
  rw [← segmentMap_val] at hm
  have he : 8*b*((n:ℝ)+1)/D' = E*((n:ℝ)+1)/b^s := by
    change 8*b*((n:ℝ)+1)/(b^s/(4*b^L)) = 32*b^(L+1)*((n:ℝ)+1)/b^s
    rw [div_div_eq_mul_div,pow_succ]
    ring
  have hpow : (b^s)^α = (b^α)^s := by
    rw [← Real.rpow_natCast_mul hb'.le,mul_comm (s:ℝ) α,Real.rpow_mul_natCast hb'.le]
  have hfct : (8*b*((n:ℝ)+1)/D')^α = E^α * decayRate^s * ((n:ℝ)+1)^α := by
    rw [he,Real.div_rpow (by positivity) (pow_nonneg hb'.le _),Real.mul_rpow hE (by positivity),hpow]
    dsimp only [decayRate]
    rw [Real.rpow_neg hb'.le,inv_pow]
    ring
  have hweight : ((n:ℝ)+1)^α ≤ Orbit.weight a n :=
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha).trans_eq
      (Real.rpow_natCast ((n:ℝ)+1) a)
  have hm' : lpNorm Y.val (↑(2*p:ℕ)) v.q.toMeasure ≤ D₀ * decayRate^s * X := by
    refine hm.trans ?_
    change D * ((8*b*((n:ℝ)+1)/D')^α * lpNorm x.val (↑(2*p:ℕ)) v.q.toMeasure) ≤ _
    rw [hfct]
    calc
      _ = D₀*decayRate^s * (((n:ℝ)+1)^α * lpNorm x.val (↑(2*p:ℕ)) v.q.toMeasure) := by dsimp only [D₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hweight lpNorm_nonneg)
        (mul_nonneg hD₀ (pow_nonneg hdecayRate.le _))
  let M := (2*D₀+C)*decayRate^s*X
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMp : 2*lpNorm Y.val (↑(2*p:ℕ)) v.q.toMeasure ≤ M := by
    refine (mul_le_mul_of_nonneg_left hm' zero_le_two).trans ?_
    have hcp : 2*D₀ ≤ 2*D₀+C := le_add_of_nonneg_right hC
    calc
      2*(D₀*decayRate^s*X) = (2*D₀)*decayRate^s*X := by ring
      _ ≤ M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcp (pow_nonneg hdecayRate.le s)) hX
  have htail (j' : ℕ) (hj : cutoff H (n+1)+U*s < j') :
      ‖(source v.fixed).slice cubes j' Y.val‖ ≤ ((j'+1:ℝ)*r'^j')^p * M := by
    have hlarge : cutoff H (n+1) < j' := by omega
    have hl := hspace s n z hs₀ hz.1 f j' hlarge
    simp only [← hf] at hl
    rw [← segmentMap_val] at hl
    have hrate := hU s j' (by omega : U*s ≤ j')
    rw [one_pow,one_mul] at hrate
    have hprice : C*‖x.val‖ ≤ (2*D₀+C)*X :=
      mul_le_mul (le_add_of_nonneg_left (mul_nonneg zero_le_two hD₀)) hnx
        (norm_nonneg _) (add_nonneg (mul_nonneg zero_le_two hD₀) hC)
    refine hl.trans ?_
    calc
      _ = ((j'+1:ℝ)*r^j') * (C*‖x.val‖) := by ring
      _ ≤ _ := (mul_le_mul hrate hprice (mul_nonneg hC (norm_nonneg _)) (by positivity)).trans_eq
        (by dsimp only [M]; ring)
  have hsized := late_cost hp hs hs' hM hMp htail k
  refine hsized.trans ((mul_le_mul_of_nonneg_right (shifted_radius hZ H U k (n+1) s) hM).trans ?_)
  have hwj : Orbit.weight j (n+1) ≤ (2:ℝ)^j * Orbit.weight j n := by
    unfold Orbit.weight
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hWs : Orbit.weight (k+1) s * ρ^s ≤ W :=
    (weight_sum _ hρ hρ').le_tsum s (fun u _ => mul_nonneg (zero_le_one.trans (weight_one ..))
      (pow_nonneg hρ.le _))
  have hstep : Orbit.weight (k+1) s * decayRate^s ≤ W * (b^(-T)*ρ)^s := by
    rw [hρω,mul_pow,mul_left_comm (Orbit.weight (k+1) s) ((b^(-T)*ρ)^s)]
    exact (mul_le_mul_of_nonneg_left hWs
      (pow_nonneg (mul_nonneg (Real.rpow_nonneg hb'.le _) hρ.le) _)).trans_eq (mul_comm ..)
  change (G * Orbit.weight (k+1) s * Orbit.weight j (n+1)) * M ≤ _
  dsimp only [M,X,C₀]
  have hprod := mul_le_mul hwj hstep
    (mul_nonneg (zero_le_one.trans (weight_one ..)) (pow_nonneg hdecayRate.le _))
    (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
      (zero_le_one.trans (weight_one ..)))
  calc
    _ = (G*(2*D₀+C)) * (Orbit.weight j (n+1) * (Orbit.weight (k+1) s * decayRate^s)) * X := by ring
    _ ≤ (G*(2*D₀+C)) * (((2:ℝ)^j * Orbit.weight j n) *
      (W*(b^(-T)*ρ)^s)) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) hX
    _ = _ := by simp only [b,X,Orbit.weight,pow_add]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
