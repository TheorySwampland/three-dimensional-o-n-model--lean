module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The complete fee of changing a nonsingleton support. At a fixed
choice of spatial radius the long-arm gain is arbitrary, provided
the input fee includes a sufficiently large power on nonsingletons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Atlas Pressure.Geometry

namespace Model

variable {M : Model F} {hb : 0 < b} {t : Finset (Cell (n*b))} {y : Finset (Cell n)}
    {hh : 0 ≤ H} {γ : ℝ}

variable (h : Route hb t y) (hn : 0 < n) (hb' : 4 ≤ b)
    (ht : (contact (n*b) H hh).Connected t) (hH : 16 ≤ H) (hL : H ≤ 3*M.radius)

def assign : M.Space (n*b) t →L[ℝ] M.Space n y :=
  transfer (fit h hn hb' ht hH hL) (by positivity) (charge hn (hb := hb) ht)

theorem assign_bound :
    ‖assign h hn hb' ht hH hL‖ ≤ (b:ℝ)^M.exponent * exp (M.toll H*t.card) :=
  bound _ _ _

theorem assign_atom (x : M.Label Cell.center (1/((n*b:ℕ):ℝ)) t) :
    assign h hn hb' ht hH hL (M.atom x) = M.atom (keep (fit h hn hb' ht hH hL) x) :=
  transfer_atom _ _ _ _

variable (M) (hh)

include hH hL in
theorem receipt (ha : 0 < A) (hc : 8*(M.toll H+2) ≤ A) (hp : 0 ≤ p)
    (hd : M.exponent+γ ≤ p) :
    ∃ D ≥ (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ n, ∀ hn : 0 < n, ∀ hb : 0 < b, ∀ hb' : 4 ≤ b,
      ∀ t : Finset (Cell (n*b)), ∀ ht : (contact (n*b) H hh).Connected t,
      2 ≤ t.card → ∀ y : Finset (Cell n), ∀ h : Route hb t y,
      (8*t.card ≤ b → y.card ≤ 1) →
      Price.weight b p A y.card * ‖assign h hn hb' ht hH hL‖ ≤
        exp D * (b:ℝ)^(-γ) * Price.weight b p A t.card := by
  obtain ⟨D,hD,hc'⟩ := Price.grid hh ha hc
  refine ⟨D,hD,?_⟩
  filter_upwards [hc',tendsto_natCast_atTop_atTop.eventually
      (Price.eventual (M.exponent+γ) (show (0:ℝ) < 1/8 by norm_num))]
    with b hg he n hn hb hb' t ht hm y h hy
  have hw : 0 ≤ Price.weight b p A y.card := by
    unfold Price.weight Price.extra
    split <;> positivity
  refine (mul_le_mul_of_nonneg_left (assign_bound h hn hb' ht hH hL) hw).trans
    (Price.discount (by exact_mod_cast hb) hp hd he hm ?_ ?_)
  · intro hs
    apply hy
    have h₁ : (8:ℝ)*t.card ≤ b := by linarith only [hs]
    exact_mod_cast h₁
  · have hf := hg n hn hb t ht y h.inside
    linarith only [hf,mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) t.card),
      Nat.cast_nonneg (α := ℝ) t.card,Nat.cast_nonneg (α := ℝ) y.card]

end Model


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
