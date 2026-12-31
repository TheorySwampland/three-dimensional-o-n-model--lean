module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Ratio
public import ONModel3D.StatisticalMechanics.Cylinder.High.Rotate
import Mathlib.Tactic

/-! For any even period the expectations of a test of the first half
under one and two periods differ by at most the square root of eight
times the opposite-layer information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open FixedCenter.Large.Cylinder (power square)

def window (r : ℕ) (σ : Torus a b d → Spin N) (i : Fin (r+1)) : Slice N b d :=
  fun x => σ ((i.val : ZMod a.val),x)

private theorem integral_window {r : ℕ} (hr : r < a.val)
    {F : (Fin (r+1) → Slice N b d) → ℝ} (hF : Continuous F) :
    (∫ σ, F (window r σ) * Real.exp (energy N a b d β h σ) ∂prior (Torus a b d) N) =
      segment (law N b d) (step N b d β h) r
        (power (law N b d) (step N b d β h) (a.val-1-r)) F := by
  have he (σ : Torus a b d → Spin N) : window r σ = part hr (rows σ) := by
    funext i x
    have ht := ZMod.natCast_zmod_val (ZMod.finEquiv a.val (i.castLE hr))
    rw [FixedCenter.Large.Fold.val_finEquiv] at ht
    exact congrArg (fun t => σ (t,x)) ht
  simp only [step_product, he]
  refine (integral_rows (L := a) (fun s => F (part hr s) *
    ∏ i, step N b d β h (s i, s (i+1)))).trans ?_
  rcases a with ⟨n,hn⟩
  cases n with
  | zero => omega
  | succ n => exact ring_segment (step_symm N b d β h) (by exact Nat.le_of_succ_le_succ hr) hF

private theorem twice_return {n : ℕ} (hn : a.val = n+n+2) :
    power (law N b d) (step N b d β h) ((2*a : ℕ+).val-1-(n+1)) =
      power (law N b d) (power (law N b d) (step N b d β h) n) 2 := by
  rw [power_power]
  congr 1
  change 2*a.val-1-(n+1) = _
  omega

theorem half_bound (he : Even a.val) (hs : 4 * I N a b d β h ≤ 1)
    {F : (Fin (a.val/2+1) → Slice N b d) → ℝ} (hF : Continuous F) (hb : ∀ s, |F s| ≤ 1) :
    (mean (energy N a b d β h) (fun σ => F (window (a.val/2) σ)) -
      mean (energy N (2*a) b d β h) (fun σ => F (window (a.val/2) σ)))^2 ≤
      8 * I N a b d β h := by
  have ha := a.pos
  obtain ⟨n,hn⟩ : ∃ n, a.val = n+n+2 := by
    obtain ⟨k,hk⟩ := he
    exact ⟨k-1, by omega⟩
  have hr : a.val / 2 = n+1 := by omega
  revert F
  rw [hr]
  intro F hF hb
  have h₁ : n+1 < a.val := by omega
  have h₂ : n+1 < (2*a : ℕ+).val := by change n+1 < 2*a.val; omega
  have hw := integral_window (N := N) (b := b) (d := d) (β := β) (h := h)
    h₂ (F := fun _ => 1) continuous_const
  simp only [twice_return hn, one_mul] at hw
  have hz := half_square N b d β h he
  rw [half, hr, Nat.add_sub_cancel] at hz
  rw [LeeYang.mean, LeeYang.mean, integral_window h₁ hF, integral_window h₂ hF,
    show a.val-1-(n+1) = n by omega, twice_return hn]
  exact segment_bound (step_pos N b d β h) hF hb (Z_pos _ _ _ _ _ _) (Z_pos _ _ _ _ _ _)
    hz hw.symm (High.double N b d β h he) hs

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
