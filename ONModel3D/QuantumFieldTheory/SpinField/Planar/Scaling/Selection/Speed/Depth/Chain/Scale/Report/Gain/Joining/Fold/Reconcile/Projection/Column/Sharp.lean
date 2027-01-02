module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Subtract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Sharp

/-! Compare two exterior reports on the very same transfer. Large
separations use the geometric estimate on each report. For short
separations the difference is tested against the inner marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset WordJet PowerSeries
open Real (exp)
open Relay (System)
open Relay.Era (Estimate)
open Lag (observed)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {W : Finset Site} {S : System (↥W → A) κ} {X O O' : (↥W → A) → Direction}
    {B R ρ H K M τ ε σ : ℝ} {n j k : ℕ} {d : Relay.Fee κ}

theorem sharp (h : Relay.Route S d n)
    (ha : Estimate S B R O X n d.k ρ M) (hb : Estimate S B R O' X n d.k ρ M)
    (hp : Relay.Near.Price S d (h.panel n) (O-O') (K * exp (-τ*j)) H)
    (hρ : 0 ≤ ρ) (hm : M + M ≤ exp (ε*j))
    (hn : n ≤ d.m) (hB : 1 ≤ B) (hξ : d.ξ ≤ exp (-τ*j))
    (hσ : 0 < σ) (hd : d.r = Arm.test σ d.k j)
    (hf : exp (σ*j)*Relay.Near.factor κ H K ≤ exp (ε*j)) :
    Lag.Band.Sharp S X (O-O') B R n d.k j ρ (Relay.Near.exponent B d.B) τ ε := by
  refine ⟨?_,fun i hi b o ho => ⟨?_,?_⟩⟩
  · rw [Lag.observed_sub,map_sub]
    exact (abs_sub _ _).trans ((add_le_add ha.first hb.first).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hm (pow_nonneg hρ _)))
  · rw [Relay.Near.term_sub,map_sub]
    exact (abs_sub _ _).trans ((add_le_add (ha.term i hi b o ho)
      (hb.term i hi b o ho)).trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hm (pow_nonneg hρ _)))
  exact Relay.Near.coefficient h hp hn hi hB hξ hσ hd hf b ho

theorem three {u c q γ : ℝ}
    (hr : Lag.Band.Rate ρ γ τ u c q)
    (h : Lag.Band.Sharp S X (O-O') B R n k j ρ γ τ ε)
    (hn : u*j ≤ n) (hε : 0 ≤ ε) (hc : 4*ε ≤ c)
    (hl : ∀ i < n, ∀ b o, o ≤ k → |coeff o (S.column B R X i b)| ≤ exp (ε*j))
    {v w a : ℝ} (hv : |v - coeff k (observed S B R O X n)| ≤ a)
    (hw : |w - coeff k (observed S B R O' X n)| ≤ a) :
    |v-w| ≤ a + (1+Lag.Band.coefficient κ k q)*exp (-(c/2)*j) + a := by
  have ht := Lag.Band.Sharp.bound hr h hn hε hc hl
  rw [Lag.observed_sub,map_sub] at ht
  rw [abs_sub_comm] at hw
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hv ht)) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
