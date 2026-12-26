module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.RefreshAverage

/-! The independent replacement can be made with the same fixed test spin at every
site before taking its uniform mean. This allows signal estimates averaged over sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Scan Information PhaseDiagram Function
open Moderate.Variance (Tame)
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T]
  {R : ℕ} {H : Config T N → ℝ} {P : Plan T R} {F : Table T R N} {c M : ℝ}

theorem avg_refresh (hp : Coins P) (hH : Continuous H)
    (hF : ∀ x ω, Tame (F x ω)) (h₀ : ∀ x ω σ, 0 ≤ F x ω σ)
    (hc : 0 ≤ c) (hb : ∀ (x : T) σ u, Real.exp (H (update σ (.inr x) u)) ≤ c * Real.exp (H σ))
    (hm : ∀ u, avg H P (fun x ω σ => F x ω (update σ (.inr x) u)) ≤ M) :
    avg H P F ≤ c * M := by
  exact weighted_refresh (sphereLaw N) (P := P) (M := M) hp hc
    (fun x ω => mean H (F x ω))
    (fun x ω u => mean H (fun σ => F x ω (update σ (.inr x) u)))
    (fun x ω => refresh_integrable (I := Vertex T) (N := N) (H := H) (F := F x ω) (.inr x) hH (hF x ω))
    (fun x ω => refresh_le (I := Vertex T) (N := N) (H := H) (F := F x ω) (.inr x) hH (hF x ω) (h₀ x ω) (hb x)) hm

variable {κ : Type} [Fintype κ] {k : ℕ} {β s h : ℝ} (hab : a ≠ b)
  {P : Plan (DyadicTorus k) R} (D : Channel (DyadicTorus k → Spin N) κ)

/-- Site signal centered under the full, unconditional lattice law. -/
def deviation (ν : Expectation (T → Spin N)) (F : Spin N → ℝ) (x : T) :=
  centered ν (Information.signal F x)

omit [Fintype T] [DecidableEq T] in
theorem deviation_continuous (ν : Expectation (T → Spin N)) {f : Spin N → ℝ}
    (hf : Continuous f) (x : T) : Continuous (deviation ν f x) :=
  continuous_centered _ _ (continuous_signal hf x)

theorem proposals_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : Coins P) {r j : Fin R} (hr : r ≤ j)
    (hu : ∀ z : Disc a b,
      risk hab (Record.continuous_dyadicAction β a b k s h) P j D
        (entrance hab (dyadicAction β a b k s h) P r)
        (deviation (priorLaw β a b k s h) (density hab z)) ≤ M) :
    let H := dyadicAction β a b k s h
    let hH := Record.continuous_dyadicAction β a b k s h
    avg H P (proposals hab hH P r D) ≤ Real.exp 6 *
      (toll * (M + (s + h) ^ 2 * avg H P (entrance hab H P r))) := by
  intro H hH
  let w := entrance hab H P r
  have hw := entrance_weight hab hH P r
  have hwt (x ω) : Tame (w x ω) := weight_bounded hab P r x ω hw
  let A := proposals hab hH P r D
  have ha (x ω) : Tame (A x ω) := proposed_tame hab hH D P (P.atSite r x) ω
  refine avg_refresh (F := A) (c := Real.exp 6) hp hH ha (fun x ω => proposed_nonneg hab hH D P (P.atSite r x) ω)
    (Real.exp_pos _).le (exp_refresh_le (β := β) hab hs hs1 hh hh1) fun u => ?_
  let z := spinProj a b u
  let f := deviation (priorLaw β a b k s h) (density hab z)
  have hf (x) : Continuous (f x) :=
    deviation_continuous _ (Record.continuous_reading hab (Record.density_mem hab z)) x
  let G : Table (DyadicTorus k) R N := fun x ω σ => w x ω σ *
    D.gain (posterior hab hH (pre hab H P ω (P.atSite r x)) σ) (f x)
  have hg (x ω) : Tame (G x ω) :=
    tame_mul (hwt x ω) (gain_tame hab hH D (levels_pre hab H P ω (P.atSite r x) hH) (hf x))
  have h₁ := hp.avg_mono hH (fun x ω => tame_update (I := Vertex (DyadicTorus k)) (F := A x ω) (.inr x) (ha x ω) u)
    (fun x ω => ((hg x ω).add ((hwt x ω).const_mul ((s + h) ^ 2))).const_mul toll)
    (fun x ω σ => proposed_update_le (β := β) hab D hs hs1 hh hh1 P r x ω σ u)
  refine h₁.trans ?_
  rw [Sweep.avg_const_mul, Sweep.avg_add P hH hg (fun x ω => (hwt x ω).const_mul _),
    Sweep.avg_const_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((pre_risk hab hH P j D hp hr hw hf).trans (hu z)) le_rfl) toll_pos.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
