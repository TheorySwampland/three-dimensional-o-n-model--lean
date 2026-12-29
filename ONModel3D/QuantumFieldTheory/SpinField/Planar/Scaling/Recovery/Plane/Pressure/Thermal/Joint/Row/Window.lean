module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Gap
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A comparison width below one quarter of the gap lets the four
complete blocks pay for arbitrary gap lengths on the original scale. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Filter StatisticalMechanics
open Balance (reflected)
open Balance.Heat.Board.Pillow (surface)
open Pressure.Thermal.Pillow (alternate four)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

theorem window :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b c : ℕ+, ∀ g : ℕ,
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
        let T := reflected (D.layer n)
        let S := reflected (E.layer n ∘ ports n γ)
        let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val
        ∀ B : ℝ, 0 < B → ∃ c' : ℝ, 4*(T^k).trace^2*(S^k).trace^2*B < c' ∧
          ‖T‖^r * ‖S‖^r * c'^2 ≤ Real.exp (2*V*g*Flat.pressure + K*g + ε*R.val) * B^2 := by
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
  intro d a b c g hd hd' ha ha' hb hb' hc hc' hg hg'
  let k : ℕ+ := ⟨g/4,by omega⟩
  have hQk : Q ≤ k := show Q.val ≤ g/4 by omega
  have hk' : (k.val : ℝ) ≤ (32*C)*Q.val :=
    cap ((show (k.val : ℝ) ≤ g by exact_mod_cast (Nat.div_le_self g 4)).trans hg')
  filter_upwards [hwindow d a b c k (hQR.trans hd) (cap hd') (hQR.trans ha) (cap ha')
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
