module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Tangent
import Mathlib.Tactic.Linarith

/-! Comparison from a background and a first-order solve. Only
their affine sum enters the experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

open Reference.Intermediate (stop)
variable {a : Schedule} {s : ∀ j, State (V j)}

namespace Prefix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Prefix a) (w : Tower V m a.r p.C a.L) {U : E → V 0} {D : E → E →L[ℝ] V 0}
    {g : E →L[ℝ] E} {b c : E} {B y v : ∀ i, V i} {Y : V 0} {K F : ℝ}

theorem compare (hd : a.d₀ ≤ d)
    (hn : ∀ j ≤ m, (w.count j : ℝ) ≤ a.N * (a.b^3)^(m-j))
    (hU : Regular U D a.r p.C)
    (hg : (w.sign 0 ∘ U) =ᶠ[𝓝 b] (U ∘ g))
    (hb : g b = b) (hc : g c = -c) (ho : w.sign 0 (y 0) = -y 0)
    (hr : ‖b‖ ≤ a.r) (hw : ‖c‖ ≤ K*size a.ε (a.u d) m 0)
    (hk : K*size a.ε (a.u d) m 0 ≤ a.r)
    (hF : p.C*K^2 + F ≤ a.H) (hM : F ≤ p.M)
    (h₀ : ‖Y-y 0‖ ≤ F * size a.ε (a.u d) m 0 ^ 2)
    (hB : U b = B 0) (hT : ∀ j < m, B (j+1) = w.T j (B j))
    (hY : ∀ j < m, y (j+1) = w.D j 0 (y j))
    (hD : D b c = v 0)
    (hv : ∀ j < stop p.k m, v (j+1) = w.D j (B j) (v j))
    (hbase : ∀ i ≤ m, ‖B i‖ ≤ a.r ∧ p.C*‖B i‖ ≤ 1 ∧ ‖B i‖ ≤ p.C * (a.ρ^2)^i)
    (hy : ∀ i ≤ m, ‖y i‖ ≤ (p.C-1) * size a.ε (a.u d) m i)
    (hp : ∀ i ≤ stop p.k m,
      ‖v i - y i‖ ≤ p.A * size a.ε (a.u d) m i * (a.ρ^2)^i) :
    a.Compared d m (w.Z 0 (U (b+c))) (w.Z 0 (U b)) (w.Z 0 Y) := by
  let z := Tuning.input U D b c Y (y 0)
  have h₁ (i) (hi : i ≤ m) := w.base z hB hT hi
  have h₂ (i) (hi : i ≤ m) := w.source z (y := y) rfl hY hi
  have ht : stop p.k m ≤ m := Nat.sub_le _ _
  have h₃ (i) (hi : i ≤ stop p.k m) := w.tangent z ht h₁ hD hv hi
  refine w.compared hd p.regular hn (w.runs z) (p.tune w hd (w.runs z) ?_ ?_ ?_ ?_ ?_ ?_)
  · exact (Tuning.initial hU hr hw hk h₀).trans (mul_le_mul_of_nonneg_right hF (sq_nonneg _))
  · exact initial_parity (hU.first b (hr.trans (le_add_of_nonneg_right p.radius.le))) hg hb hc ho Y
  · exact h₀.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  · intro i hi
    rw [h₁ i hi]
    exact hbase i hi
  · intro i hi
    rw [h₂ i hi]
    exact hy i hi
  · intro i hi
    rw [h₃ i hi,h₂ i (hi.trans ht)]
    exact hp i hi

end Prefix

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
