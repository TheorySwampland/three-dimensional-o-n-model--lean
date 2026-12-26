module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Raw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Approx

/-! Uniform endpoint approximation at every bounded exterior degree
on the selected mesh tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Coupled (Clear pair raw product_difference)
open Collision.Ring (Stack)
open Collision.Evolution (Fits Budget Band FitsAt BudgetAt)
open Replica.Free (Legs)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem approx_at {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    (U : Tail) (hn : (U.val : Filter ℕ) ≤ Γ.net) (hs : FitsAt Q A S) (k d : ℕ)
    {V W : ℕ → ℝ × ℝ} {v w : ℝ × ℝ}
    (hv : Tendsto V atTop (𝓝 v)) (hw : Tendsto W atTop (𝓝 w)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |pair ν z S k (V n) (W n) a P N - pair ν z S k v w a P N| ≤ ε := by
  obtain ⟨M, _, hb⟩ := raw_bound_at U hn hs (2 + (k+k+2) + d)
  let err (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
    2 * Evolution.size (x.1-v) * (2 * Evolution.size x.2 * M) + 2 * Evolution.size v * (2 * Evolution.size (x.2-w) * M)
  have hc : Continuous err := by unfold err Evolution.size; fun_prop
  have ht := (hc.tendsto (v,w)).comp (hv.prodMk_nhds hw)
  rw [show err (v,w) = 0 by simp [err, Evolution.size]] at ht
  filter_upwards [ht.eventually_le_const hε] with n hεn
  filter_upwards [hb] with a ha P N hp hd
  refine le_trans (product_difference (k := k) (F := raw ν z S a P N) (M := M)
    (V n) (W n) v w ?_) hεn
  intro i j l m hij hlm
  exact ha hp i j l m (by omega)

theorem approx (U : Tail) (hs : Fits Q A S) (k d : ℕ) {V W : ℕ → ℝ × ℝ} {v w : ℝ × ℝ}
    (hv : Tendsto V atTop (𝓝 v)) (hw : Tendsto W atTop (𝓝 w)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |pair ν z S k (V n) (W n) a P N - pair ν z S k v w a P N| ≤ ε :=
  approx_at (Γ := Ring.homogeneous Δ) U U.property hs.general k d hv hw hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
