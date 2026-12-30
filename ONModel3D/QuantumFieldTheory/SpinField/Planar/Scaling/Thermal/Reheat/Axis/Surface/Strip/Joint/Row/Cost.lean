module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Gap
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the thermal gap and paired column charges on the same angular mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (gluing)
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length_alternate pairing ports)
open Filter StatisticalMechanics

set_option synthInstance.maxSize 1024

theorem gap :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b c k : ℕ+),
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R ≤ k → k.val ≤ C*R.val →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ 3 →
        let W := alternate d a
        let H := alternate b c
        let D := surface W H four
        let E := surface W H fourᶜ
        let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
        let T := reflected (Strip.Board.Double.layer β D n)
        let S := reflected (Strip.Board.Double.layer β E n ∘ ports n γ)
        let g := 4*k.val+r
        let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val
        ∀ B : ℝ, 0 < B → ∃ c' : ℝ, 4*(T^k.val).trace^2*(S^k.val).trace^2*B < c' ∧
          ‖T‖^r * ‖S‖^r * c'^2 ≤ Real.exp (2*V*g*Strip.Flat.pressure β + K*g + ε*R.val) * B^2 := by
  obtain ⟨K, hK, h⟩ := Strip.Pillow.bound
  refine ⟨2*K+6, by linarith, ?_⟩
  intro C ε hC hε
  filter_upwards [h hC (show 0 < ε/28 by positivity)] with R hR
  intro β d a b c k hd hD ha hA hb hB hc hC' hk hK'
  filter_upwards [hR β d a b c k hd hD ha hA hb hB hc hC' hk hK'] with n hn
  intro r hr
  dsimp only
  intro B hB'
  let W := alternate d a
  let H := alternate b c
  let D := surface W H four
  let E := surface W H fourᶜ
  let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let T := reflected (Strip.Board.Double.layer β D n)
  let S := reflected (Strip.Board.Double.layer β E n ∘ ports n γ)
  let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val
  let i := gluing W H four
  let o := gluing W H fourᶜ
  obtain ⟨ht, htrace⟩ := inner_transfer β d a b c n
  obtain ⟨hs, htrace'⟩ := outer_transfer β d a b c n
  have hti : (T^k.val).trace = Periodic.Z β n k (i.step 0) (i.step 1) := htrace k
  have hso : (S^k.val).trace = Periodic.Z β n k (o.step 0) (o.step 1) := htrace' k
  have htpos : 0 < (T^k.val).trace := hti ▸ Periodic.Z_pos β n k (i.step 0) (i.step 1)
  have hspos : 0 < (S^k.val).trace := hso ▸ Periodic.Z_pos β n k (o.step 0) (o.step 1)
  let z := (T^k.val).trace * (S^k.val).trace
  have hzpos : 0 < z := mul_pos htpos hspos
  have hz : z ≤ Real.exp ((k.val:ℝ)*(2*V*Strip.Flat.pressure β+2*K)+(ε*R.val)/14) := by
    have hi := (abs_le.mp hn.1.1).2
    have ho := (abs_le.mp hn.2.1.1).2
    let vi : ℝ := Fintype.card (Planar.Recovery.Plane.Pressure.Thermal.Cell (Planar.Recovery.Plane.Pressure.Thermal.Pillow.shape W H four))
    let vo : ℝ := Fintype.card (Planar.Recovery.Plane.Pressure.Thermal.Cell (Planar.Recovery.Plane.Pressure.Thermal.Pillow.shape W H fourᶜ))
    have hcard : vi + vo = 2*V := (Planar.Recovery.Plane.Pressure.Thermal.Pillow.card_total d a b c).trans (by dsimp [V]; ring)
    calc
      z = Real.exp (Real.log (T^k.val).trace + Real.log (S^k.val).trace) := by
        rw [Real.exp_add, Real.exp_log htpos, Real.exp_log hspos]
      _ ≤ Real.exp ((vi+vo)*k.val*Strip.Flat.pressure β+2*K*k.val+(ε*R.val)/14) := by
        apply Real.exp_le_exp.mpr
        rw [hti, hso]
        change Real.log (Periodic.Z β n k (i.step 0) (i.step 1)) -
          vi*k.val*Strip.Flat.pressure β ≤ K*k.val+(ε/28)*R.val at hi
        change Real.log (Periodic.Z β n k (o.step 0) (o.step 1)) -
          vo*k.val*Strip.Flat.pressure β ≤ K*k.val+(ε/28)*R.val at ho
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

theorem window :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b c : ℕ+), ∀ g : ℕ,
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R.val ≤ g → (g : ℝ) ≤ C*R.val →
      ∀ᶠ n : ℕ in atTop,
        let k := g/4
        let r := g%4
        let W := alternate d a
        let H := alternate b c
        let D := surface W H four
        let E := surface W H fourᶜ
        let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
        let T := reflected (Strip.Board.Double.layer β D n)
        let S := reflected (Strip.Board.Double.layer β E n ∘ ports n γ)
        let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val
        ∀ B : ℝ, 0 < B → ∃ c' : ℝ, 4*(T^k).trace^2*(S^k).trace^2*B < c' ∧
          ‖T‖^r * ‖S‖^r * c'^2 ≤ Real.exp (2*V*g*Strip.Flat.pressure β + K*g + ε*R.val) * B^2 := by
  obtain ⟨K,hK,h⟩ := gap
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  have hlarge : ∀ᶠ R : ℕ+ in Cylinder.Shape.widths, 16 ≤ R.val :=
    (eventually_ge_atTop (⟨16,by decide⟩ : ℕ+)).filter_mono Cylinder.Shape.widths_le
  filter_upwards [Cylinder.Skew.choose_even (c := 1/16)
      (h (C := 32*C) (ε := ε) (mul_pos (by norm_num) hC) hε) (by norm_num),hlarge]
    with R hR h16
  have hp : (1/16 : ℝ) * R.val ≤ (R.val / 8 : ℕ) := by
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
      (by exact_mod_cast (show R.val ≤ (R.val/8)*16 by omega))
  obtain ⟨Q,_,hQ,hcomp,hwindow⟩ := hR (R.val/8) hp
  have hscale : (R.val : ℝ) ≤ 32*Q.val := by linarith only [hcomp]
  have hQR : Q ≤ R := show Q.val ≤ R.val by omega
  have cap {n : ℕ} (hn : (n : ℝ) ≤ C*R.val) : (n : ℝ) ≤ (32*C)*Q.val := calc
    _ ≤ C * (32*Q.val) := hn.trans (mul_le_mul_of_nonneg_left hscale hC.le)
    _ = _ := by ring
  intro β d a b c g hd hd' ha ha' hb hb' hc hc' hg hg'
  let k : ℕ+ := ⟨g/4,by omega⟩
  have hQk : Q ≤ k := show Q.val ≤ g/4 by omega
  have hk' : (k.val : ℝ) ≤ (32*C)*Q.val :=
    cap ((show (k.val : ℝ) ≤ g by exact_mod_cast (Nat.div_le_self g 4)).trans hg')
  filter_upwards [hwindow β d a b c k (hQR.trans hd) (cap hd') (hQR.trans ha) (cap ha')
      (hQR.trans hb) (cap hb') (hQR.trans hc) (cap hc') hQk hk'] with n hn
  have hh := hn (g%4) (by omega)
  dsimp only at hh ⊢
  have hgap : 4*k.val+g%4 = g := by dsimp [k]; omega
  rw [hgap] at hh
  intro B hB
  obtain ⟨c',hc',hbound⟩ := hh B hB
  refine ⟨c',hc',hbound.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have hQR' : (Q.val : ℝ) ≤ R.val := Nat.cast_le.mpr (show Q.val ≤ R.val from hQR)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hQR' hε.le)

def jointCost (R d a b : ℕ+) (L g : ℕ) (K M ε : ℝ) : ℝ :=
  let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*b : ℕ+).val
  let u := charge β R d b L K ε
  let v := charge β R a b L K ε
  Real.exp (2*V*g*Strip.Flat.pressure β + M*g + ε*R.val) * ((u*u)*(v*v))^2

set_option maxHeartbeats 1200000 in
theorem joint :
    ∃ (K : ℕ → ℝ) (M : ℝ), (∀ q, 0 ≤ K q) ∧ 0 ≤ M ∧
    ∀ {C ε : ℝ}, 0 < C → 0 < ε →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b : ℕ+) (q L g : ℕ),
      2*R.val ≤ d.val → d.val ≤ C*R.val → 2*R.val ≤ a.val → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R.val ≤ g → (g:ℝ) ≤ C*R.val →
      Even d.val → Even a.val → Even (d.val-g-1) →
      2*R.val ≤ d.val-g-1 → 2 ≤ q → (q:ℝ) ≤ C → L = q*d.val-g →
      ∀ᶠ n in atTop, Paid β n d a b b L g (jointCost β R d a b L g (K q) M ε) := by
  obtain ⟨K,hK,h⟩ := uniform
  obtain ⟨M,hM,h'⟩ := window
  refine ⟨K,M,hK,hM,?_⟩
  intro C ε hC hε
  filter_upwards [h hC hε,h' hC hε] with R hR hR' β d a b q L g hd hD ha hA hb hB
    hg hG ed ea et ht hq hq' hl
  have hd' : R ≤ d := show R.val ≤ d.val by omega
  have ha' : R ≤ a := show R.val ≤ a.val by omega
  filter_upwards [hR β d a b q L g hd hD ha hA hb hB ed ea et ht hq hq' hl,
    hR' β d a b b g hd' hD ha' hA hb hB hb hB hg hG] with n hn hn'
  let u := charge β R d b L (K q) ε
  let v := charge β R a b L (K q) ε
  have hu : 0 < u := charge_pos ..
  have hv : 0 < v := charge_pos ..
  have hcost := hn' (u*u*(v*v)) (mul_pos (mul_pos hu hu) (mul_pos hv hv))
  have he := paid β n d a b b L (g/4) (g%4)
    (w := jointCost β R d a b L g (K q) M ε) hn.1 hn.2 hcost
  rwa [Nat.div_add_mod] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
