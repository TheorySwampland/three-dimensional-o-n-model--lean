module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Trace

/-! A three-point estimate after an exterior identification. The
inner dyadic radius need not be a record. The charge envelope at this
radius pays for both parts of the reflected six-point function.
The remote geometry is chosen even before the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Ring.Lattice.Certificate (echo)
open Ring.Patch (oneRoot)
open Scaling.Thermal.Ring (identify patches)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Critical (pointDecayConstant mem_box_norm sub_mem_double_box)
open Stress.Fixed.Construction.WallGate (exteriorPin)
open NonGaussian.Qualification (amplitude)
open NonGaussian.NearLeg (width)
open NonGaussian.Threshold (axial)
open Weak.Exterior (arm arm_pos signal passage echo_bound)
open Weak (level level_pos level_sq)
open Jump (tile guide)
open Arrival (four place place_eq)
open Decay.Radial (rad)

variable {P ρ : ℝ}

private theorem change_price {u b d : ℝ} (hb : 0 < b) (hd : 0 < d) (A M c : ℝ) :
    ((2*(M*u/b)^2 + (A*u/b*c)^2)/d)*b^2 =
      ((2*M^2 + (A*c)^2)/d)*u^2 := by
  field_simp

private theorem reflected (hρ : 2 ≤ ρ) (hh : ρ < 3) (hP : 0 < P) :
    ∃ D > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      ∀ v ∈ box (6*2^i), v ∉ box (2^j) → ∀ (n : Normal) (k : ℤ), k.natAbs = 21*(8*2^i) →
      P * echo (XY.freeState β) n k (signal 0 v) ≤
        (D * width (XY.freeState β) ρ j * level β (2^i)) ^ 2 := by
  obtain ⟨A,hA,ha⟩ := Axis.uniform (zero_le_two.trans hρ) hh
  obtain ⟨M,hM,hm⟩ := Compare.envelope_ratio hρ hh
  obtain ⟨d,hd,hD⟩ := Weak.Peak.enlarged 168
  let a := (2*M^2 + (A*pointDecayConstant)^2) / d
  have he : 0 < a := by unfold a; positivity
  refine ⟨Real.sqrt (P*a),by positivity,?_⟩
  intro β i j hij hp v hv hgap n k hk
  let ν := XY.freeState (β:ℝ)
  let u := width ν ρ j
  let b := amplitude ν (2^(j+1))
  have hν := Return.Active.band β
  have hu : 0 < u := Ratio.Window.width_pos hν ρ j
  have hb : 0 < b := hν.amplitude_pos _
  have hu' : amplitude ν (2^i) * axial ν (2^j) ≤ M*u/b * b * Packing.density β i := by
    rw [div_mul_cancel₀ _ hb.ne']
    exact hm β j i (by omega) hp
  have hx (z o w z' : Site) (ho : o ∈ tile (2^(j+1)) z) (hw : w-o ∉ box (2^(j+1)/2))
      (hr : 128*2^(j+1) ≤ rad (z'-z)) :
      fourPoint ν o o w z' ≤ A*u/b * b * guide β z z' := by
    rw [div_mul_cancel₀ _ hb.ne',Return.Label.center hν]
    refine (ha β (rad (z'-z)/16) j _ _ (Axis.gap hw) (Axis.distance ho hr)).trans_eq ?_
    change A * guide β z z' * u = A*u * guide β z z'
    ring
  have ht := echo_bound (M := M*u/b) hij hd (show 0 < A*u/b by positivity)
    (hD β i hp) hu' hx n hk hv hgap
  refine (mul_le_mul_of_nonneg_left ht hP.le).trans_eq ?_
  have hd' : Packing.density β i = level β (2^i)^2 := (level_sq (in_band β.property) _).symm
  rw [change_price hb hd,hd',mul_pow _ (level β (2^i)),mul_pow (Real.sqrt (P*a)),
    Real.sq_sqrt (mul_pos hP he).le]
  change P * (a * u^2 * level β (2^i)^2) = _
  change _ = P*a*u^2*level β (2^i)^2
  ring

theorem cover (ht : Current.BoundedTwist) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {ρ : ℝ}, 2 ≤ ρ → ρ < 3 →
    ∃ A > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (z : Site) (P : Site → ↥(box N)),
      (∀ u ∈ box (3*2^i), (P u).val = z + u) →
      (∀ u ∈ box (3*2^i), ∀ x ∈ S, (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (P u).val‖) →
      ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
      ∀ x ∈ box (3*2^i), ∀ v ∈ box (3*2^i), ∀ w ∈ box (3*2^i),
      v-x ∉ box (2^j) → w-x ∉ box (2^j) →
      four (identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot S))
        (some (P v)) (some (P w)) (some (P x)) (some (P x)) q ≤
        fourPoint (XY.freeState β) (P x).val (P x).val (P v).val (P w).val +
          A * width (XY.freeState β) ρ j * Packing.density β i := by
  obtain ⟨B,hB,hp⟩ := exteriorPin ht
  obtain ⟨L,hL,hA⟩ := Remote.absorb (by positivity : 0 ≤ 8 * arm B ^ 2)
  let K := max 32 L
  have hK : 32 ≤ K := le_max_left ..
  have he := arm_pos hB.le
  have ha : 0 < patches K := by unfold patches; positivity
  refine ⟨32*K,by omega,?_⟩
  intro ρ hρ hρ'
  obtain ⟨D,hD,hE⟩ := reflected hρ hρ' hB
  refine ⟨4 * arm B * patches K * D,by positivity,?_⟩
  intro β i j hij hpeak N S z P hz hs q hq x hx v hv w hw h₁ h₂
  have hβ := in_band β.property
  have hi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hb := Ratio.Window.width_pos (Return.Active.band β) ρ j
  let b := width (XY.freeState β) ρ j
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
  have he' := hE β i j hij hpeak
  refine le_trans (passage (β := β) hp hB.le hK hL (le_max_right ..)
    hi hu.le S (P x) (P v) (P w) hS (mem v hv) (mem w hw)
    (by rw [eq v hv]; exact hd v hv) (by rw [eq w hw]; exact hd w hw)
    (he' _ (mem v hv) (by rwa [eq v hv])) (he' _ (mem w hw) (by rwa [eq w hw])) hq) ?_
  refine le_of_eq (congrArg (_ + ·) ?_)
  change _ = _ * b * (X β (2^i) / (↑(2^i:ℕ):ℝ)^3)
  rw [← level_sq hβ]
  ring

private theorem initial {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {F : Site → I} {β : Band}
    {n r : ℕ} {x a e : Site} (hf : Jump.full G q F β (2^n))
    (hx : x ∈ box (3*2^n)) (ha : a ∈ box (3*2^n)) (he : e ∈ box (3*2^n))
    (hxe : 112*(r:ℝ) ≤ dist x e) :
    four G (F x) (F x) (F a) (F e) q ≤ 8 * axial (XY.freeState β) (6*r) := by
  have hv : response G q (F x) (F e) ≤ 2 * axial (XY.freeState β) (6*r) := by
    refine (hf x hx e he).trans (mul_le_mul_of_nonneg_left
      ((Return.Active.band β).magnetic_order.le_axis ?_) zero_le_two)
    rw [← dist_eq_norm,dist_comm]
    push_cast
    linarith only [hxe,Nat.cast_nonneg (α := ℝ) r]
  have hu : response G q (F x) (F a) ≤ 2 := by
    refine (hf x hx a ha).trans ?_
    exact mul_le_of_le_one_right zero_le_two
      ((le_abs_self _).trans (abs_spinTwoPoint_le_one (XY.freeState β) _))
  have ht := Jump.wick G q (F x) (F x) (F a) (F e)
  rw [response_comm G q (F e) (F x),response_comm G q (F a) (F x)] at ht
  linarith only [ht,mul_le_mul hu hv (response_nonneg ..) zero_le_two]

private theorem paid {A d Z B W u g K : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hW : 0 < W) (hu : 0 < u) (hg : 0 ≤ g)
    (h₁ : B ≤ (2:ℝ)^ρ * W) (h₂ : d * u ≤ g)
    (hK : Z + A * (2:ℝ)^ρ / d ≤ K) :
    Z * g * W + A * B * u ≤ K * W * g := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK hW.le) hg)
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hA.le) hu.le
  have he : A * ((2:ℝ)^ρ * W) * u = A * (2:ℝ)^ρ / d * W * (d * u) := by field_simp
  rw [he] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ A * (2:ℝ)^ρ / d * W by positivity))
  linarith only [hy]

theorem three (ht : Current.BoundedTwist) :
    ∃ H ≥ (1:ℕ), ∀ {ρ : ℝ}, 2 ≤ ρ → ρ < 3 →
    ∃ K ≥ (1:ℝ), ∀ (β : Band) (n : ℕ), Weak.Peak β n →
    ∀ (N l : ℕ), H+3 ≤ l → ∀ R : Finset ↥(box N), R.Nontrivial →
    ∀ S : Finset (Option ↥(box N)),
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R)
    ∀ w f, Remote.Frame G (oneRoot R) S f w (l*2^n) →
      (∀ x ∈ box (l*2^n), w+x ∈ box N) →
      let P := oneRoot R ∘ place N w
      ∀ q, 0 ≤ q → q ≤ 1 → Jump.full G q P β (2^n) →
      ∀ (j r : ℕ), 72*2^j ≤ r → r ≤ 2^n →
      ∀ x ∈ box (3*2^n), ∀ a ∈ box (3*2^n), ∀ e ∈ box (3*2^n),
        (2:ℝ)^j ≤ dist x a → 112*(r:ℝ) ≤ dist x e →
        four G (P x) (P x) (P a) (P e) q ≤
          K * width (XY.freeState β) ρ j * axial (XY.freeState β) (6*r) := by
  obtain ⟨H,hH,hcover⟩ := cover ht
  refine ⟨H,hH,?_⟩
  intro ρ hρ hh
  obtain ⟨A,hA,ha⟩ := hcover hρ hh
  obtain ⟨Z,_,hz⟩ := Axis.uniform (zero_le_two.trans hρ) hh
  obtain ⟨d,hd,hD⟩ := Weak.Peak.enlarged 6
  let b := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1 ^ 2
  have hb : 0 < b := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  let K := max 1 (max (8/b) (Z + A * (2:ℝ)^ρ / d))
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨K,hK,?_⟩
  intro β n hp N l hl R hR S G w f hf hm P q _ hq hfull j r hj hr x hx a ha' e he hxa hxe
  have hν := Return.Active.band β
  have hnn := hν.axial_nonneg (6*r)
  cases j with
  | zero =>
    have hb' : b ≤ width (XY.freeState β) ρ 0 :=
      (Ratio.floor β.property (le_refl 1)).trans
        (Long.Range.self_le_dyadicWeight (amplitude (XY.freeState β)) ρ 0)
    have hk : 8 / b ≤ K := (le_max_left ..).trans (le_max_right ..)
    exact (initial hfull hx ha' he hxe).trans (mul_le_mul_of_nonneg_right
      (((div_le_iff₀ hb).mp hk).trans
        (mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hK))) hnn)
  | succ j =>
    have hh : 2^(j+1) ≤ (2:ℕ)^n := by omega
    have hjn : j+1 ≤ n := (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).le_iff_le.mp hh
    have h₀ := Nat.mul_le_mul_right (2^n) hl
    rw [Nat.add_mul] at h₀
    have hroom (u) (hu : u ∈ box (3*2^n)) : w + u ∈ box N :=
      hm _ (Critical.Cut.box_subset (by omega) hu)
    have hdist (v : Site) (hv : v ∈ box (3*2^n)) (y : ↥(box N)) (hy : y ∈ R) :
        (↑(H*2^n:ℕ):ℝ) ≤ 4 * ‖y.val - (place N w v).val‖ := by
      rw [place_eq hroom v hv]
      have h₁ : (↑(l*2^n:ℕ):ℝ) < ‖y.val-w‖ :=
        lt_of_not_ge (mt mem_box_norm.mpr (hf.exterior hR y hy))
      have h₂ := norm_le_norm_sub_add (y.val-w) v
      rw [sub_sub] at h₂
      have h₃ := (Nat.cast_le (α := ℝ)).mpr h₀
      rw [Nat.cast_add] at h₃
      linarith only [h₁,h₂,h₃,mem_box_norm.mp hv,norm_nonneg (y.val-(w+v))]
    have hg (u : Site) (hu : u ∈ box (3*2^n)) : P u = some (place N w u) := by
      refine ite_eq_right ?_
      intro hu'
      have ht' := hdist u hu _ hu'
      rw [sub_self,norm_zero,mul_zero] at ht'
      exact (show (0:ℝ) < ↑(H*2^n:ℕ) by positivity).not_ge ht'
    have hr' : 72 * (2:ℝ)^(j+1) ≤ r := by exact_mod_cast hj
    have h₁ : a-x ∉ box (2^j) := by
      rw [mem_box_norm,← dist_eq_norm,dist_comm,Nat.cast_pow,Nat.cast_two]
      exact not_le.mpr ((pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self j)).trans_le hxa)
    have h₂ : e-x ∉ box (2^j) := by
      rw [mem_box_norm,← dist_eq_norm,dist_comm,Nat.cast_pow,Nat.cast_two]
      rw [pow_succ] at hr'
      linarith only [hr',hxe,show 0 < (2:ℝ)^j by positivity]
    have hupper := ha β n j hjn hp N R w (place N w) (place_eq hroom) hdist q hq
      x hx a ha' e he h₁ h₂
    rw [Return.Label.center hν,place_eq hroom a ha',place_eq hroom e he,place_eq hroom x hx,
      add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at hupper
    have hl' := hz β (6*r) (j+1) (a-x) (e-x)
      (by rw [← dist_eq_norm,dist_comm]; exact hxa)
      (by rw [← dist_eq_norm,dist_comm]; push_cast; linarith only [hr',hxe,Nat.cast_nonneg (α:=ℝ) r])
    have hw : width (XY.freeState β) ρ j ≤ (2:ℝ)^ρ * width (XY.freeState β) ρ (j+1) := by
      have h := Long.Range.dyadicWeight_scale (amplitude (XY.freeState β)) ρ (Nat.le_succ j)
      rw [pow_succ,mul_div_cancel_left₀ _ (by positivity)] at h
      exact h
    have hd' : d * Packing.density β n ≤ axial (XY.freeState β) (6*r) := by
      apply hD β n hp
      rw [mem_box_norm,Pi.norm_single,Int.norm_natCast]
      exact Nat.cast_le.mpr (by omega)
    have hy := paid hA hd (Ratio.Window.width_pos hν ρ (j+1))
      (Packing.density_pos (in_band β.property) n) hnn hw hd'
      (show Z + A * (2:ℝ)^ρ / d ≤ K from (le_max_right ..).trans (le_max_right ..))
    rw [hg x hx,hg a ha',hg e he,four,Sector.residual_comm,add_comm (Pi.single (some (place N w a)) 1)]
    exact hupper.trans ((add_le_add hl' le_rfl).trans hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
