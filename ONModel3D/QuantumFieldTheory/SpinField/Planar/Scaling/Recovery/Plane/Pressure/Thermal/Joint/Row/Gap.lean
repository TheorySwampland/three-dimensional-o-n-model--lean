module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two thermal traces pay for the four complete blocks of the
gap. The same traces bound the operator norms for the residual layers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Filter StatisticalMechanics
open Balance (reflected)
open Balance.Heat.Board.Pillow (surface)
open Pressure.Thermal.Pillow (alternate four gluing)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

private theorem scalar_gap {k r : ℕ} (hk : 0 < k) (hr : r ≤ 3)
    {a z L e B : ℝ} (ha : 0 ≤ a) (hz : 0 < z) (he : 0 ≤ e) (hB : 0 < B)
    (hpow : a^k ≤ z) (htrace : z ≤ Real.exp ((k:ℝ)*L + e/14)) :
    let g := 4*k+r
    ∃ c' : ℝ, 4*z^2*B < c' ∧
      a^r*c'^2 ≤ Real.exp ((g:ℝ)*L + 6*g + e)*B^2 := by
  let g := 4*k+r
  let u := L + e/(14*(k:ℝ))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hg : (4 : ℝ) ≤ g := by exact_mod_cast (show 4 ≤ g by dsimp [g]; omega)
  have hgr : (g : ℝ) ≤ 7*k := by
    exact_mod_cast (show g ≤ 7*k by dsimp [g]; omega)
  have hz' : z ≤ (Real.exp u)^k := by
    rw [← Real.exp_natCast_mul]
    convert htrace using 1
    congr 1
    dsimp [u]
    field_simp
  have ha' : a ≤ Real.exp u :=
    le_of_pow_le_pow_left₀ hk.ne' (Real.exp_pos _).le (hpow.trans hz')
  have herr : (g:ℝ) * (e/(14*(k:ℝ))) ≤ e := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      (g : ℝ) * e ≤ (14 * (k : ℝ)) * e :=
        mul_le_mul_of_nonneg_right (hgr.trans (by linarith only [hk'])) he
      _ = _ := by ring
  have h25 : (25 : ℝ) ≤ Real.exp (6*(g:ℝ)) :=
    (show (25 : ℝ) ≤ 6*(g:ℝ)+1 by linarith).trans (Real.add_one_le_exp _)
  refine ⟨5*z^2*B, ?_, ?_⟩
  · have h : 0 < z^2 * B := mul_pos (pow_pos hz _) hB
    linarith only [h, show 5*z^2*B-4*z^2*B = z^2*B by ring]
  calc
    _ = 25 * (a^r * z^4) * B^2 := by ring
    _ ≤ 25 * ((Real.exp u)^r * ((Real.exp u)^k)^4) * B^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ ha ha' _) (pow_le_pow_left₀ hz.le hz' _)
          (pow_nonneg hz.le _) (pow_nonneg (Real.exp_pos _).le _)) (by norm_num)) (sq_nonneg _)
    _ = 25 * Real.exp ((g:ℝ)*u) * B^2 := by
      rw [← pow_mul, ← pow_add, show r+k*4 = g by dsimp [g]; omega, ← Real.exp_natCast_mul]
    _ ≤ Real.exp (6*(g:ℝ)) * Real.exp ((g:ℝ)*u) * B^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h25 (Real.exp_pos _).le) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      dsimp [u]
      linarith only [herr, show (g:ℝ)*(L+e/(14*(k:ℝ))) =
        (g:ℝ)*L+(g:ℝ)*(e/(14*(k:ℝ))) from mul_add ..]

theorem gap :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b c k : ℕ+,
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R ≤ k → k.val ≤ C*R.val →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ 3 →
        let W := alternate d a
        let H := alternate b c
        let D := surface W H four
        let E := surface W H fourᶜ
        let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
        let T := reflected (D.layer n)
        let S := reflected (E.layer n ∘ ports n γ)
        let g := 4*k.val+r
        let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val
        ∀ B : ℝ, 0 < B → ∃ c' : ℝ, 4*(T^k.val).trace^2*(S^k.val).trace^2*B < c' ∧
          ‖T‖^r * ‖S‖^r * c'^2 ≤ Real.exp (2*V*g*Flat.pressure + K*g + ε*R.val) * B^2 := by
  obtain ⟨K, hK, h⟩ := Thermal.Pillow.bound
  refine ⟨2*K+6, by linarith, ?_⟩
  intro C ε hC hε
  filter_upwards [h hC (show 0 < ε/28 by positivity)] with R hR
  intro d a b c k hd hD ha hA hb hB hc hC' hk hK'
  filter_upwards [hR d a b c k hd hD ha hA hb hB hc hC' hk hK'] with n hn
  intro r hr
  dsimp only
  intro B hB'
  let W := alternate d a
  let H := alternate b c
  let D := surface W H four
  let E := surface W H fourᶜ
  let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let T := reflected (D.layer n)
  let S := reflected (E.layer n ∘ ports n γ)
  let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val
  let i := gluing W H four
  let o := gluing W H fourᶜ
  obtain ⟨ht, htrace⟩ := inner_transfer d a b c n
  obtain ⟨hs, htrace'⟩ := outer_transfer d a b c n
  have hti : (T^k.val).trace = Thermal.Matrix.Z n k (i.step 0) (i.step 1) := htrace k
  have hso : (S^k.val).trace = Thermal.Matrix.Z n k (o.step 0) (o.step 1) := htrace' k
  have htpos : 0 < (T^k.val).trace := hti ▸ Thermal.Matrix.Z_pos n k (i.step 0) (i.step 1)
  have hspos : 0 < (S^k.val).trace := hso ▸ Thermal.Matrix.Z_pos n k (o.step 0) (o.step 1)
  let z := (T^k.val).trace * (S^k.val).trace
  have hzpos : 0 < z := mul_pos htpos hspos
  have hz : z ≤ Real.exp ((k.val:ℝ)*(2*V*Flat.pressure+2*K)+(ε*R.val)/14) := by
    have hi := (abs_le.mp hn.1.1).2
    have ho := (abs_le.mp hn.2.1.1).2
    let vi : ℝ := Fintype.card (Thermal.Cell (Thermal.Pillow.shape W H four))
    let vo : ℝ := Fintype.card (Thermal.Cell (Thermal.Pillow.shape W H fourᶜ))
    have hcard : vi + vo = 2*V := (Thermal.Pillow.card_total d a b c).trans (by dsimp [V]; ring)
    calc
      z = Real.exp (Real.log (T^k.val).trace + Real.log (S^k.val).trace) := by
        rw [Real.exp_add, Real.exp_log htpos, Real.exp_log hspos]
      _ ≤ Real.exp ((vi+vo)*k.val*Flat.pressure+2*K*k.val+(ε*R.val)/14) := by
        apply Real.exp_le_exp.mpr
        rw [hti, hso]
        change Real.log (Thermal.Matrix.Z n k (i.step 0) (i.step 1)) -
          vi*k.val*Flat.pressure ≤ K*k.val+(ε/28)*R.val at hi
        change Real.log (Thermal.Matrix.Z n k (o.step 0) (o.step 1)) -
          vo*k.val*Flat.pressure ≤ K*k.val+(ε/28)*R.val at ho
        nlinarith only [hi, ho]
      _ = _ := by rw [hcard]; congr 1; ring
  have hpow : (‖T‖*‖S‖)^k.val ≤ z := by
    rw [mul_pow]
    exact mul_le_mul (norm_pow_le_trace ht k.pos) (norm_pow_le_trace hs k.pos)
      (pow_nonneg (norm_nonneg _) _) htpos.le
  obtain ⟨c', hc', hcost⟩ := scalar_gap k.pos hr
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hzpos
    (mul_nonneg hε.le (Nat.cast_nonneg R.val)) hB' hpow hz
  refine ⟨c', ?_, ?_⟩
  · change 4*(T^k.val).trace^2*(S^k.val).trace^2*B < c'
    exact (show 4*(T^k.val).trace^2*(S^k.val).trace^2*B = 4*z^2*B by dsimp [z]; ring).trans_lt hc'
  · change ‖T‖^r * ‖S‖^r * c'^2 ≤ _
    rw [mul_pow] at hcost
    refine hcost.trans_eq ?_
    congr 2
    dsimp only [V]
    push_cast
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
