module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use two fixed radii in the middle segment. Pricing both
radii before the geometric decomposition gives the same
measurable majorant to every piece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Set Real Filter Biarc
open Tip (Allow)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

def fixed (A C l L : ℝ) := 128*(1000*A)*L/l + 28*L*(1000*C)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {M : Set ℂ → VonNeumannAlgebra H}
    {T m A C l L K q u w w₀ w₁ t d e h : ℝ} {B D : ℝ × ℝ → ℝ≥0∞}

local notation "𝓜" => planeNet G.net

def Middle (X : H) (M : Set ℂ → VonNeumannAlgebra H) (q w₀ w₁ L h : ℝ) : Prop :=
  ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {a B}, Allow B a →
    Pays X M (4*w₀) w₀ (L*d) (L*d) 1 B → Pays X M (4*w₁) w₁ (L*d) (L*d) 1 B →
      Allow (Tip.middle X M h d q) (L*a)

theorem larger (h : Pays X M (4*w) w t d e B) (hi : B ≤ D) :
    Pays X M (4*w) w t d e D :=
  fun z hz P Q Y f g hp hq hy h₁ h₂ h₃ hh =>
    (h z hz P Q Y f g hp hq hy h₁ h₂ h₃ hh).trans (hi z)

theorem fixed_nonneg (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 0 < l) (hL : 0 < L) :
    0 ≤ fixed A C l L := by unfold fixed; positivity

theorem fixed_price (hm : 1 ≤ m) (hl : 0 < l) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hL : 0 < L) (hd : 0 < d) (w : ℝ) :
    amount (exterior A m w) (interior C m w) l (L*d) (L*d) ≤
      d*(fixed A C l L * strong m) := by
  have h₁ := mul_le_mul_of_nonneg_left (min_bound hm ha w)
    (show 0 ≤ 128*(L*d)/l by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (min_bound hm hc (Bridge.short (4*w)))
    (show 0 ≤ 28*(L*d) by positivity)
  unfold amount feeCost exterior interior fixed
  exact (le_of_eq (by ring)).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

theorem Readings.center [TopologicalSpace.SeparableSpace H]
    (r : Readings G ξ T m l u A C) (hL : 0 < L)
    (h₀ : w₀ ∈ Ioc (0:ℝ) u) (h₁ : w₁ ∈ Ioc (0:ℝ) u)
    (hk : 2*L*fixed A C l L ≤ K)
    (hc : Middle (ξ T) 𝓜 q w₀ w₁ L h) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Allow (Tip.middle (ξ T) 𝓜 h d q) (d*(K*strong m)) := by
  have hl := r.duration.pos
  have hz : Tendsto (fun x : ℝ => L*x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul L)
  filter_upwards [hc,self_mem_nhdsWithin,hz.eventually_le_const (half_pos hl),
    hz.eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with d hd hp hl' ht
  have hd' : 0 < d := hp
  have ha : L*d ∈ Ioc 0 (l/2) := ⟨by positivity,hl'⟩
  have hb : L*d ∈ Ioc (0:ℝ) (1/8) := ⟨by positivity,ht⟩
  obtain ⟨B,hB,hB'⟩ := r.read h₀ ha hb (one_pow 2)
  obtain ⟨D,hD,hD'⟩ := r.read h₁ ha hb (one_pow 2)
  have hh := fixed_price r.mass hl r.first r.second hL hd'
  refine (hd ((hB.relax (hh w₀)).add (hD.relax (hh w₁)))
    (larger hB' fun _ => le_add_of_nonneg_right bot_le)
    (larger hD' fun _ => le_add_of_nonneg_left bot_le)).relax ?_
  have hs : 0 < strong m := Real.rpow_pos_of_pos (zero_lt_one.trans_le r.mass) _
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hs.le) hd'.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
