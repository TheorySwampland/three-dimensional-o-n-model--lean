module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Six
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Exterior

@[expose] public section
noncomputable section

/-! On a susceptibility peak, the charge envelope comparison gives a uniform price for every reflected three-point signal at a smaller regular radius. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Qualification (amplitude)
open Ring.Lattice.Certificate (echo)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Current.Twist.Row.Label.Axis (anchor)

namespace Exterior

variable {C P ρ : ℝ}

theorem echo_price (hρ : 2 ≤ ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) (hP : 0 < P) :
    ∃ D > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^(j+1)) →
      ∀ v ∈ box (6*2^i), v ∉ box (2^j) → ∀ (n : Normal) (k : ℤ), k.natAbs = 21*(8*2^i) →
      P * echo (XY.freeState β) n k (signal 0 v) ≤
        (D * amplitude (XY.freeState β) (2^(j+1)) * level β (2^i)) ^ 2 := by
  obtain ⟨A,hA,ha⟩ := anchor (zero_le_two.trans hρ) hρ' (zero_lt_one.trans_le hC)
  obtain ⟨M,hM,hm⟩ := Current.Twist.Row.Label.Compare.ratio hρ hρ' hC
  obtain ⟨d,hd,hD⟩ := Weak.Peak.enlarged 168
  let a := (2*M^2 + (A*pointDecayConstant)^2) / d
  have he : 0 < a := by unfold a; positivity
  refine ⟨Real.sqrt (P*a),by positivity,?_⟩
  intro β i j hij hp hr v hv hgap n k hk
  have ht := echo_bound hij hd hA (hD β i hp) (hm β i j hij hp hr)
    (ha β j hr) n hk hv hgap
  refine (mul_le_mul_of_nonneg_left ht hP.le).trans_eq ?_
  have he' : Packing.density β i = level β (2^i)^2 := (level_sq (in_band β.property) _).symm
  rw [he',mul_pow _ (level β (2^i)),mul_pow (Real.sqrt (P*a)),Real.sq_sqrt (mul_pos hP he).le]
  unfold a
  ring

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

/-! Uniform four-point comparison after identifying an arbitrary remote set. The error keeps the smaller charge amplitude and the density at the larger susceptibility peak. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge Arrival
open NonGaussian.Qualification (amplitude)
open Thermal.Ring (identify patches)
open Ring.Patch (oneRoot)
open Stress.Fixed.Construction.WallGate (exteriorPin)
open Critical (sub_mem_double_box)

namespace Exterior

theorem cover (ht : Current.BoundedTwist) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {ρ C : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ C →
    ∃ A > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^(j+1)) →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (z : Site) (P : Site → ↥(box N)),
      (∀ u ∈ box (3*2^i), (P u).val = z + u) →
      (∀ u ∈ box (3*2^i), ∀ x ∈ S, (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (P u).val‖) →
      ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
      ∀ x ∈ box (3*2^i), ∀ v ∈ box (3*2^i), ∀ w ∈ box (3*2^i),
      v-x ∉ box (2^j) → w-x ∉ box (2^j) →
      four (identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot S))
        (some (P v)) (some (P w)) (some (P x)) (some (P x)) q ≤
        fourPoint (XY.freeState β) (P x).val (P x).val (P v).val (P w).val +
          A * amplitude (XY.freeState β) (2^(j+1)) * Packing.density β i := by
  obtain ⟨B,hB,hp⟩ := exteriorPin ht
  obtain ⟨L,hL,hA⟩ := Remote.absorb (by positivity : 0 ≤ 8 * arm B ^ 2)
  let K := max 32 L
  have hK : 32 ≤ K := le_max_left ..
  have he := arm_pos hB.le
  have ha : 0 < patches K := by unfold patches; positivity
  refine ⟨32*K,by omega,?_⟩
  intro ρ C hρ hρ' hC
  obtain ⟨D,hD,hE⟩ := echo_price hρ hρ' hC hB
  refine ⟨4 * arm B * patches K * D,by positivity,?_⟩
  intro β i j hij hpeak hr N S z P hz hs q hq x hx v hv w hw h₁ h₂
  have hβ := in_band β.property
  have hi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hb := (Return.Active.band β).amplitude_pos (2^(j+1))
  let b := amplitude (XY.freeState β) (2^(j+1))
  have hu : 0 < D * b * level β (2^i) := mul_pos (mul_pos hD hb) (level_pos hβ hi)
  have eq (y : Site) (hy : y ∈ box (3*2^i)) : (P y).val - (P x).val = y - x := by
    rw [hz _ hy,hz _ hx,add_sub_add_left_eq_sub]
  have mem (y : Site) (hy : y ∈ box (3*2^i)) : (P y).val - (P x).val ∈ box (6*2^i) := by
    rw [eq y hy,show 6*2^i = 2*(3*2^i) by ring]
    exact sub_mem_double_box hy hx
  have hS (u : ↥(box N)) (h : u ∈ S) :
      (↑(K*(8*2^i):ℕ):ℝ) ≤ ‖u.val-(P x).val‖ := by
    have h' := hs x hx u h
    push_cast at h' ⊢
    linarith only [h']
  have hd := hA β β.property i hpeak x hx
  have he' := hE β i j hij hpeak hr
  refine le_trans (passage (β := β) hp hB.le hK hL (le_max_right ..)
    hi hu.le S (P x) (P v) (P w) hS (mem v hv) (mem w hw)
    (by rw [eq v hv]; exact hd v hv) (by rw [eq w hw]; exact hd w hw)
    (he' _ (mem v hv) (by rwa [eq v hv])) (he' _ (mem w hw) (by rwa [eq w hw])) hq) ?_
  refine le_of_eq (congrArg (_ + ·) ?_)
  change _ = _ * b * (X β (2^i) / (↑(2^i:ℕ):ℝ)^3)
  rw [← level_sq hβ]
  ring

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

/-! The remote anchor after identifying any sufficiently distant set. Its price is the same ordinary axial guide as in the free graph and is independent of the ratio of the two radii. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian Bridge Arrival
open NonGaussian.Qualification (amplitude)
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open Critical (sub_mem_double_box mem_box_norm)
open Decay.Radial (rad mem_box_iff rad_add_le)
open Current.Twist.Row.Jump (guide tile mem_tile)

namespace Exterior

theorem guide_lower :
    ∃ d > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      ∀ z x v : Site, x ∈ box (3*2^i) → v ∈ box (3*2^i) →
        x ∈ tile (2^(j+1)) z → d * Packing.density β i ≤ guide β z v := by
  obtain ⟨d,hd,he⟩ := Weak.Peak.enlarged 9
  refine ⟨d,hd,?_⟩
  intro β i j hij hp z x v hx hv h
  have ha := mem_box_iff.mp (sub_mem_double_box hv hx)
  have hb := mem_box_iff.mp (mem_tile.mp h)
  have hc : 2^(j+1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hij
  have hu := rad_add_le (v-x) (x-z)
  rw [sub_add_sub_cancel] at hu
  let a := rad (v-z)/16
  have hs : a ≤ 9*2^i := by unfold a; omega
  let u : Site := Pi.single 0 (a:ℤ)
  have hm : u ∈ box (9*2^i) := by
    unfold u
    rw [mem_box_norm,Pi.norm_single,Int.norm_eq_abs]
    simpa using (Nat.cast_le (α := ℝ)).mpr hs
  exact he β i hp u hm

theorem anchor (ht : Current.BoundedTwist) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {ρ C : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ C →
    ∃ A > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^(j+1)) →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (o : Site) (P : Site → ↥(box N)),
      (∀ u ∈ box (3*2^i), (P u).val = o + u) →
      (∀ u ∈ box (3*2^i), ∀ x ∈ S, (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (P u).val‖) →
      ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
      ∀ z x w v : Site, x ∈ box (3*2^i) → w ∈ box (3*2^i) → v ∈ box (3*2^i) →
      x ∈ tile (2^(j+1)) z → w-x ∉ box (2^(j+1)/2) → 128*2^(j+1) ≤ rad (v-z) →
      four (identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot S))
        (some (P w)) (some (P v)) (some (P x)) (some (P x)) q ≤
        A * amplitude (XY.freeState β) (2^(j+1)) * guide β z v := by
  obtain ⟨H,hH,hH'⟩ := cover ht
  refine ⟨H,hH,?_⟩
  intro ρ C hρ hρ' hC
  obtain ⟨A,hA,ha⟩ := hH' hρ hρ' hC
  obtain ⟨B,hB,hb⟩ := Current.Twist.Row.Label.Axis.anchor (zero_le_two.trans hρ) hρ'
    (zero_lt_one.trans_le hC)
  obtain ⟨d,hd,hu⟩ := guide_lower
  refine ⟨B+A/d,by positivity,?_⟩
  intro β i j hij hp hr N S o P hP hs q hq z x w v hx hw hv htile hgap hfar
  have hvg : v-x ∉ box (2^j) := by
    rw [mem_box_iff]
    have h₁ := rad_add_le (v-x) (x-z)
    rw [sub_add_sub_cancel] at h₁
    have h₂ := mem_box_iff.mp (mem_tile.mp htile)
    rw [pow_succ] at h₂ hfar
    have h₃ : 0 < (2:ℕ)^j := by positivity
    omega
  have hwg : w-x ∉ box (2^j) := by
    rwa [pow_succ,Nat.mul_div_cancel _ (by decide : (0:ℕ) < 2)] at hgap
  have hν := Return.Active.band β
  refine (ha β i j hij hp hr N S o P hP hs q hq x hx w hw v hv hwg hvg).trans ?_
  rw [Return.Label.center hν (P x).val (P w).val (P v).val,hP w hw,hP v hv,hP x hx,
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← Return.Label.center hν x w v,
    add_mul,add_mul]
  refine add_le_add (hb β j hr z x w v htile hgap hfar) ?_
  have h₀ := hν.amplitude_pos (2^(j+1))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hu β i j hij hp z x v hx hv htile)
    (mul_pos (div_pos hA hd) h₀).le)
  field_simp


theorem frame (ht : Current.BoundedTwist) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {ρ C : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ C →
    ∃ A > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^(j+1)) →
      ∀ (N l L : ℕ), H+3 ≤ l → 128 ≤ L → 6*2^(j+1) ≤ 2^i →
      ∀ (R : Finset ↥(box N)), R.Nontrivial → ∀ (S : Finset (Option ↥(box N))),
      let G := identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R)
      ∀ w p, Remote.Frame G (oneRoot R) S p w (l*2^i) →
        (∀ u ∈ box (l*2^i), w+u ∈ box N) → ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
          Current.Twist.Row.Label.Anchor G q (oneRoot R ∘ place N w)
            β A (amplitude (XY.freeState β) (2^(j+1))) (2^i) (2^(j+1)) L := by
  obtain ⟨H,hH,hH'⟩ := anchor ht
  refine ⟨H,hH,?_⟩
  intro ρ C hρ hρ' hC
  obtain ⟨A,hA,ha⟩ := hH' hρ hρ' hC
  refine ⟨A,hA,?_⟩
  intro β i j hij hp hr N l L hl hL hs R hR S G w p hf hm q hq
  have h₀ := Nat.mul_le_mul_right (2^i) hl
  rw [Nat.add_mul] at h₀
  have hroom (u) (hu : u ∈ box (3*2^i)) : w + u ∈ box N :=
    hm _ (Critical.Cut.box_subset (by omega) hu)
  have hd (v : Site) (hv : v ∈ box (3*2^i)) (x : ↥(box N)) (hx : x ∈ R) :
      (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (place N w v).val‖ := by
    rw [place_eq hroom v hv]
    have h₁ : (↑(l*2^i:ℕ):ℝ) < ‖x.val-w‖ :=
      lt_of_not_ge (mt Critical.mem_box_norm.mpr (hf.exterior hR x hx))
    have h₂ := norm_le_norm_sub_add (x.val-w) v
    rw [sub_sub] at h₂
    have h₃ := (Nat.cast_le (α := ℝ)).mpr h₀
    rw [Nat.cast_add] at h₃
    linarith only [h₁,h₂,h₃,Critical.mem_box_norm.mp hv,norm_nonneg (x.val-(w+v))]
  have he (u : Site) (hu : u ∈ box (3*2^i)) :
      (oneRoot R ∘ place N w) u = some (place N w u) := by
    refine ite_eq_right ?_
    intro h
    have ht' := hd u hu _ h
    rw [sub_self,norm_zero,mul_zero] at ht'
    exact (show (0:ℝ) < ↑(H*2^i:ℕ) by positivity).not_ge ht'
  intro z hz v hv hfar x hx y hy hgap
  have hsub := Current.Twist.Row.Jump.tile_subset hs hz
  rw [he _ hv,he _ (hsub hx),he _ (hsub hy),comm]
  exact ha β i j hij hp hr N R w (place N w) (place_eq hroom) hd q hq
    z x y v (hsub hx) (hsub hy) hv hx hgap ((Nat.mul_le_mul_right _ hL).trans hfar)

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
