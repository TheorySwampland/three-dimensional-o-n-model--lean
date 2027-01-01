module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Global
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a shortened gate choose the comparison radius beyond every
retained lattice point. No estimate outside the gate is required. -/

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


theorem Visit.near (h : Visit F X w M a q₀ l) (hℓ : 1 ≤ ℓ) (hl : ℓ ≤ w.L)
    (hs : ShortShape 1 ℓ (q r)) (hD : 1 ≤ D)
    (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Jet (shrink w ℓ) q r m D)
    (hb : DriftBound F a M H (slopeRate m) m) (hH : 1 ≤ H)
    (i : Fin 3) (hg : Test 1 x g)
    (hm : k+1 ≤ m) (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |value F (shrink w ℓ) q g (fun _ => 1) i r v| ≤ a^2 * amount m X.H D X.A T.K *
      ((shortCost ℓ)^3 * (H*X.Z))^m * arcCost T.n (X.Z*4*ℓ) := by
  have he := h.trim hℓ hl
  have hw : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hz := X.unit
  have hh : X.Z ≤ X.Z*4*ℓ :=
    (le_mul_of_one_le_right (zero_le_one.trans hz) (by norm_num : (1:ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) hℓ)
  have ht : (1:ℝ) ∈ Icc 1 10 := ⟨le_rfl,by norm_num⟩
  have hd := local_drift X.unit hH hb (short_lengths hs ht h.large X.minimum w)
  have hp : p ∈ Icc (0:ℝ) 1 :=
    ⟨X.p_range.1.le,X.p_range.2.trans (T.small.2.trans (by norm_num))⟩
  have ht' (R : ℝ) (hr : X.Z*4*ℓ ≤ R) : Length F (shrink w ℓ) (q r) M p R :=
    local_price ((hz.trans hh).trans hr) hp
      (short_lengths hs ht h.large (X.minimum.trans (hh.trans hr)) w)
  have h₁ : 4*(shrink w ℓ).L ≤ X.Z*4*ℓ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by norm_num) X.unit) hw.le
  exact he.bound (local_height hℓ hs le_rfl w) hd (one_le_mul_of_one_le_of_one_le hH hz)
    hD hq hj hh ht' (closed hw h₁ (zero_le_one.trans X.far))
    (Or.inl (Weight.one ..)) i hg le_rfl hm v hv

def nearPower (T : Design ν G) (m : ℕ) := exponent T.n+6*m

def nearCost {T : Design ν G} (X : Choice T m p C) (D H : ℝ) :=
  amount m X.H D X.A T.K * ((shortCost 1)^3 * (H*X.Z))^m *
    (200000*(X.Z*4)^exponent T.n)

theorem near_one (T : Design ν G) (m : ℕ) : 1 ≤ nearPower T m :=
  (exponent_one _).trans (le_add_of_nonneg_right (by positivity))

theorem near_pos (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < nearCost X D H := by
  have hs := zero_lt_one.trans_le (shortCost_one (le_refl 1))
  have hz := zero_lt_one.trans_le X.unit
  have hh := zero_lt_one.trans_le hH
  have hc := amount_pos X hD
  unfold nearCost
  positivity

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
