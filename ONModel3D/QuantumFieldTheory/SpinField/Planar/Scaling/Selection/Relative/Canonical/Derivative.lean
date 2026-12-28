module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single analytic scalar reading at the terminal scale controls
its entire word table. No analytic scalar maps are required for
the differentiated readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Canonical

open Terminal Strip Selection.Scale Chart Set

variable {ι : Type} {T : ℝ → Type} [∀ a, NormedAddCommGroup (T a)]

private theorem size (W : Strip.Field ι T) {R : ∀ a b, T a →+ T b}
    (g : List (T 1) → ℂ) {L M B : ℝ} (hl : 0 < L) (hm : 0 < M) (hb : 0 < B)
    (hw : ∀ a b, 0 < a → a < b → b ≤ 1 → ∀ i t, ‖W a b i t‖ ≤ M/(b-a) * Selection.Scale.weight L t)
    (hr : Compatible W R) (hg : ∀ t, ‖g t‖ ≤ B * Selection.Scale.weight L t) :
    ∃ C > (0:ℝ), Shift.Estimate C (fun w => expand (state W 1) w.length w.get g) := by
  let K := 2*L*M*Real.exp 1
  have hk : 0 < K := by unfold K; positivity
  let C := max B (4*K)
  have hc : 0 < C := lt_max_of_lt_left hb
  have hs (n : ℕ) (u : Fin (n+1) → ι) :
      L * ‖state W 1 (n+1) u‖ ≤ (n+1).factorial * K^(n+1) * catalan n := by
    simpa only [div_one] using state_bound (state W) W hl hm hw hr.expand one_pos le_rfl n u
  refine ⟨C,hc,fun w => ?_⟩
  refine (expansion_bound hl.le hb.le hk.le (state W 1) g hg w.length
    (fun n _ => hs n) w.get).trans ?_
  have h : (catalan w.length:ℝ) ≤ (4:ℝ)^w.length := by
    have hn : catalan w.length ≤ 4^w.length := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)
    exact_mod_cast hn
  calc
    _ ≤ B * w.length.factorial * K^w.length * 4^w.length :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = B * (4*K)^w.length * w.length.factorial := by ring
    _ ≤ C * C^w.length * w.length.factorial := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
        (by positivity) hc.le) (by positivity)
    _ = _ := by ring

variable [∀ a, NormedSpace ℝ (T a)] {G E : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : ∀ a, T a) (J : G ≃L[ℝ] E) (P : ∀ a, T a → G →L[ℝ] E)
    (Y : ∀ b a, T a → G →L[ℝ] T b) (e : ι → E)

def derivatives (g : T 1 → ℂ) (w : List ι) : ℂ := measured o J P Y e g w.length w.get

theorem initial (g : T 1 → ℂ) : derivatives o J P Y e g [] = g (o 1) := by
  simp [derivatives,measured,expand,tensor]

variable [Fintype ι] [∀ a, CompleteSpace (T a)] [CompleteSpace G]
    {ρ K : ℝ} {R : ∀ a b, T a →L[ℝ] T b}

theorem estimate (hρ : 0 < ρ)
    (hp : ∀ a ∈ Ioc (0:ℝ) 1, Majorant (P a) (o a) ρ K ∧ P a (o a) = J.toContinuousLinearMap)
    (hy : ∀ b ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioo 0 b,
      Majorant (Y b a) (o a) ρ (K/(b-a)) ∧ ‖Y b a (o a)‖ ≤ K/(b-a))
    (hr : Restricts o R P Y) {g : T 1 → ℂ} (hg : AnalyticAt ℝ g (o 1)) :
    ∃ C > (0:ℝ), Shift.Estimate C (derivatives o J P Y e g) := by
  obtain ⟨L,M,hL,hM,hu⟩ := control o J P Y hρ hp hy
  obtain ⟨p,A,B,hA,hB,hg',hb⟩ := series hg
  let D := max L A
  have hD : 0 < D := hL.trans_le (le_max_left _ _)
  have ht := (of_series hg' hb).increase (zero_le_one.trans hA) hB.le (le_max_right L A) le_rfl
  have hw (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
      Geometric (response J P Y b a) (o a) D (M/(b-a)) :=
    (hu a b ha hab hb).increase hL.le (div_pos hM (sub_pos.mpr hab)).le (le_max_left _ _) le_rfl
  obtain ⟨C,hC,hv⟩ := directions_bound hM e hw
  have hc := hr.compatible J e fun a b ha hab hb => (hu a b ha hab hb).analytic
  exact size _ _ hD hC hB hv hc ht.tensor_bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Canonical
end
