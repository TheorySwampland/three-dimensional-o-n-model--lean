module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the observed inverse price before taking the quotient. Both estimates use the same time, lattice sites, direction, and physical numerator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Reconcile.Projection (ShortRange)
open Actual.Ancestor.Shift.Scale (Bounded)
open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

def Readings (l : Filter ℕ) (w : ℕ → ℝ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)) (b : ℕ) : Prop :=
  ∀ m k M : ℕ, ∀ i : Fin 2, ∀ B : ℝ, ∀ᶠ D in atTop, ∀ᶠ s in l,
    let j := depth w D s
    ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s → ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≥ k,
      testNorm k 1 (Read.word o u R p s n x a (F.gaugePair m i) -
        measured F mark U s j x a m (b^((j:ℤ)+a).toNat) i) ≤ w s^M

theorem allowance (hw : PositiveScale l w) (hG : 0 ≤ G) (M : ℕ) :
    ∃ N : ℕ, ∀ᶠ s in l, 1 ≤ exp (G*window w s) ∧
      2*w s^N*exp (G*window w s) ≤ 1 ∧ 4*w s^N*exp (G*window w s)^3 ≤ w s^M := by
  obtain ⟨N,hN⟩ := Lag.Puncture.Tile.rate hw 4 (3*G) M
  refine ⟨N,?_⟩
  filter_upwards [hN,hw.large,hw.pos,hw.zero.eventually_le_const zero_lt_one] with s hs hv hp ht
  have he : 1 ≤ exp (G*window w s) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hG (zero_le_one.trans hv))
  have hh : 4*w s^N*exp (G*window w s)^3 ≤ w s^M := by
    rw [mul_assoc 3 G,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_natCast_mul] at hs
    linarith only [hs,pow_nonneg hp.le M]
  refine ⟨he,?_,hh⟩
  refine le_trans ?_ (hh.trans (pow_le_one₀ hp.le ht))
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hp.le N))
    (le_self_pow₀ he (by decide)) (Real.exp_pos _).le (by positivity)

theorem calibration {V : Flow.Family → ℝ} {b : ℕ} (hV : Flow.Steady F.cost F.period_pos o V)
    (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (h : Meet.BoundedCoeff l p)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (hn : ∀ m, V (F.gaugePair m 1) ≠ 0)
    (hr : Readings l w mark U o u R p b) :
    Calibrated l w mark U o u R p := by
  intro m k M B
  obtain ⟨G,hG,hG'⟩ := cost hV hf hp hw hJ hR h ho (hn m) k B
  obtain ⟨N,hN⟩ := allowance hw hG M
  filter_upwards [hr m k N 0 B,hr m k N 1 B] with D h₀ h₁
  filter_upwards [hG',hN,h₀,h₁] with s hs ht h₀ h₁ j a ha x hx
  have hh (n : ℕ) (hn : k ≤ n) :
      constantCoeff (weight F mark U s j x a m) ≠ 0 ∧
      testNorm k 1 (factor o u R p s n x a m - physical F mark U s j x a m) ≤ w s^M := by
    obtain ⟨hy,hb,hc⟩ := hs a ha x hx n hn
    have h₀' := h₀ a ha x hx n hn
    have h₁' := h₁ a ha x hx n hn
    simp only [measured,ite_eq_right (by decide : (1:Fin 2) ≠ 0)] at h₀' h₁'
    obtain ⟨hw',hd⟩ := calibrated hy ht.1 hc hb h₀' h₁' ht.2.1
    exact ⟨hw',hd.trans ht.2.2⟩
  exact ⟨(hh k le_rfl).1,fun n hn => (hh n hn).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
