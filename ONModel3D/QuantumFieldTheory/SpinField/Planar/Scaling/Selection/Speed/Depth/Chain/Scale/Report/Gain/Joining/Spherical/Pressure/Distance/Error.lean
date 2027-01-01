module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Range
import Mathlib.Tactic.Positivity

/-! Truncation loses at most half the exponential decay reserved
for one homogeneous size in the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Projection Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {H : Finset Y → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    {v : ↥(c.space ℂ G)} {z : ↥(d.space ℂ H)}
    {r : X → ℝ} {s : Y → ℝ} {A B : ℝ}

variable {f : ↥(c.space ℂ G) → ↥(d.space ℂ H)} {k : ℕ}

theorem Cone.error {a : ↥(c.space ℂ G)} (h : Cone r s k f) {C : ℝ} (hc : 0 ≤ C)
    (ha : AnalyticAt ℂ f a) (h₀ : AnalyticAt ℂ f 0)
    (he : ‖fderiv ℂ f a - fderiv ℂ f 0‖ ≤ exp (-(k:ℝ))*C) (hb : 0 ≤ B)
    (hv : Weighted r v B) :
    Weighted s ((fderiv ℂ f a - fderiv ℂ f 0) v) (exp (-(k:ℝ)/2)*(C*B)) := by
  let T := fderiv ℂ f a - fderiv ℂ f 0
  intro y
  refine le_trans ?_ (decay (a := s y) (k := k) hv hb hc
    (T.le_of_opNorm_le he (cut r (s y-(k:ℝ)/4) v)))
  refine row_bound y ?_ ?_
  · intro j hj hy
    unfold T
    rw [_root_.sub_apply,_root_.sub_apply,map_sub,map_sub,
      h.truncate ha y hj hy,h.truncate h₀ y hj hy]
  intro j hj hy hh
  by_contra! hn
  exact hh (by rw [_root_.sub_apply,map_sub,h.zero ha y hj hy hn,h.zero h₀ y hj hy hn,sub_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
