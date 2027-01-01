module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalized wide profiles satisfy the common high-order bound at the
full spatial gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

namespace Visit

theorem wide (h : Visit F X w M a q₀ l) (hw : Widths w G T.Y.μ T.e d M)
    (hh : 5 ≤ d) (hd : Range 1 ρ L c x d) (hs : Shape 1 ρ L c (q r))
    (hD : 1 ≤ D) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Jet (shrink w w.L) q r m D)
    (hb : DriftBound F a M H (slopeRate m) m) (hH : 1 ≤ H)
    (hJ : Suitable F 1 c J) (i : Fin 3) (hg : Test 1 x g)
    (hm : k+1 ≤ m) (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |value F w q g J i r v| ≤ a^2 * amount m X.H D X.A T.K *
      ((Moment.allowance L)^3 * wave H ρ c x m)^m *
      arcCost T.n (radiusCost X.Z T.P ρ L c x) := by
  let W := radiusCost X.Z T.P ρ L c x
  have he (y : Point 2) : |q r y - q r y| ≤ 1 := by simp
  have hM := h.packet.depth
  have ha : 12 * (T.e*M) ≤ M := by
    linarith only [hM,mul_le_mul_of_nonneg_right T.small.2 hM]
  have hs' (y : Point 2) (hy : ‖y‖ ≤ 4*w.L) : |q r y| ≤ M/2 := by
    have hz := Chart.length_range hs hd he (hy.trans (mul_le_mul_of_nonneg_left
      hw.outer (by norm_num : (0:ℝ) ≤ 4))) hw.domain.2 (hh.trans hw.domain.2)
    linarith only [ha,hz]
  obtain ⟨hu,hc,hρ⟩ := radius_order hd.unit hd.size x c X.unit T.cost
  have ht : ∀ R ≥ W, Length F w (q r) M p R := by
    intro R hr
    have hp : p ∈ Icc (0:ℝ) 1 := ⟨X.p_range.1.le,
      X.p_range.2.trans (T.small.2.trans (by norm_num))⟩
    apply Chart.lengths_bound hs hd he hp hh hw.domain.2 hw.outer ha
      ((exp_le_exp.mpr (by norm_num : (5:ℝ) ≤ 20)).trans (X.minimum.trans (hu.trans hr)))
      (hc.trans hr)
    exact (rpow_le_rpow_of_exponent_ge hd.unit.1 hd.unit.2
      (neg_le_neg hp.2)).trans (by rw [rpow_neg_one]; exact hρ.trans hr)
  have hr' : radiusCost X.E₀ T.P ρ L c x ≤ W :=
    mul_le_mul_of_nonneg_right X.cost (by
      have hl := hd.size
      have hh := hd.unit.1
      have hx := depth_pos x
      have hc := depth_pos c
      positivity)
  have h₀ := X.distant F rfl w M a q₀ l d h.late h.packet hw ρ L c x hd _ hs
  have hend : Ends F w a (q r) L c x W X.E₀ T.α :=
    fun b h R hR => h₀ b h R (hr'.trans hR)
  exact h.bound (ordinary hs hd w) (wave_drift hs hd hb hH hs')
    (wave_one hH hd.unit c x m) hD hq hj hu ht hend hJ i hg hd.size hm v hv

end Visit
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
