module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Limit

/-! A pressure estimate uniform over all graphs of words with bounded local transport data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}
open Five.Change (Moment)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {v C d r : ℝ}

def Pressure (G : Graph N V E) (k m : ℕ) (d C v : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {ξ : J → XY.Charge (Table V E)}, Family G ξ k m →
    ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      Moment (G.snap s) (fun x => v * ∑ j, observe G s (ξ j) x) (C * v ^ d * Fintype.card V)

theorem pressure_of_log (hC : 0 < C) (hd : d ≤ 4) (hv : Scale G.β m v)
    (hcost : shift N G.β k m v ^ r ≤ v ^ d)
    (hm : Real.log (LeeYang.mean G.H (fun σ => Real.exp (shift N G.β k m v *
      ∑ i, Harmonic.endpoint G.a G.b G.c G.d k (σ i)))) ≤
      C * shift N G.β k m v ^ r * Fintype.card V) :
    Pressure G k m d (C + (m + 1 : ℝ)) v := by
  intro J _ ξ h s hs hs'
  refine (h.mean hs hs' hv hm).mono ?_
  have h₁ : v ^ 4 ≤ v ^ d := by
    rw [← Real.rpow_natCast v 4]
    exact Real.rpow_le_rpow_of_exponent_ge hv.pos hv.small (by norm_num; exact hd)
  have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost hC.le) hn)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ (m + 1 : ℝ))) hn)).trans_eq ?_
  ring

theorem Pressure.restrict (h : Pressure G k m d C v) {n : ℕ} (hn : n ≤ m) :
    Pressure G k n d C v := by
  intro J _ ξ hξ s hs hs'
  exact h (hξ.mono hn) hs hs'

theorem Pressure.neg (h : Pressure G k m d C v) (hv : 0 ≤ v) :
    ∀ {J : Type} [Fintype J] {ξ : J → XY.Charge (Table V E)}, Family G ξ k m →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
        Moment (G.snap s) (fun x => -v * ∑ j, observe G s (ξ j) x)
          (C * v ^ d * Fintype.card V) := by
  intro J _ ξ hξ s hs hs'
  apply signed G ξ hs
  simpa only [abs_neg, abs_of_nonneg hv] using h hξ hs hs'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
