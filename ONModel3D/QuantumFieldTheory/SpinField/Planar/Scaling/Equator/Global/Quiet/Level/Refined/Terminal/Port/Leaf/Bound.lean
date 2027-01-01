module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Leaf.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply the common cut estimate at the terminal angular step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Filter
open Bow (Readout Listed Bounds)
open Latitude (belt)
open scoped Topology

variable {F : Readout} {t : ℝ × ℝ → ℝ} {D σ ε h w θ : ℝ}

theorem Ticket.terminal (g : Ticket F t D σ ε) (hh : h ∈ Ioc (0:ℝ) ε)
    (k : ℕ) (hw : 2*π/(2:ℝ)^k ≤ h^4) (i : ℕ) (hl : EndListed t h k i) :
    End F h k i (D*(2*π/(2:ℝ)^k)^(1+σ)) := by
  let w := 2*π/(2:ℝ)^k
  have he := g.small hh
  have hm : w ≤ h/10 := by
    have hx := mul_le_mul (show h^3 ≤ 1/10 from (pow_le_pow_left₀ he.1.le he.2 3).trans
      (by norm_num)) (le_refl h) he.1.le (by norm_num)
    unfold w
    linarith only [hw,hx]
  have hk : 1 ≤ k := by
    by_contra! h'
    have hk' : k = 0 := Nat.lt_one_iff.mp h'
    simp only [w,hk',pow_zero,div_one] at hm
    linarith only [hm,he.2,pi_gt_three]
  have hw' : w ∈ Ioc (0:ℝ) ε := ⟨by unfold w; positivity,by linarith only [hm,hh.2,hh.1]⟩
  have hh' : h ∈ Ioc (0:ℝ) (1/1000) := ⟨he.1,he.2.trans (by norm_num)⟩
  have hi : Bow.mark k (i+1) = Bow.mark k i+w := by
    unfold w
    linarith only [Bow.width i k]
  have plans (θ : ℝ) (ht : θ ∈ belt) :=
    let hp : Bow.pitch h k θ ∈ Icc (h/100) h := Bow.tilt_bounds ht hh' hk
    leaves ht (g.small hw') (show w/10 ≤ Bow.pitch h k θ by linarith only [hm,hp.1])
      ⟨by linarith only [hp.1,hh.1],hp.2.trans hh'.2⟩ hi
  exact ⟨g.pay _ hw' _ _ hl.2.2.1 hl.1 (fun _ ht => (plans _ ht).1),
    g.reverse hw' hl.2.1 hl.2.2.2 (fun _ ht => (plans _ ht).2)⟩

theorem Ticket.leaves (g : Ticket F t D σ ε) : Leaves F t :=
  ⟨D,g.const,σ,g.power,ε,g.size.1,fun _ hh => g.terminal hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
