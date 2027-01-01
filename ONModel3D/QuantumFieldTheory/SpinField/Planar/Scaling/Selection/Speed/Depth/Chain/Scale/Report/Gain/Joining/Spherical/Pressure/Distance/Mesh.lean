module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every admissible placement respects the physical exponential weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Atlas Geometry
variable {n b : ℕ} {A τ a : ℝ} {ha : 0 ≤ A} {hb : 0 < b} {J : Type}

theorem physical (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)
    (ha' : 0 < a) (ht : 0 ≤ τ) (hs : τ*A ≤ 1/8) (hh : 1 ≤ a*n) (z : Atlas.Space) :
    Reach (q.registration hn hb' hA) (Projection.rate (n*b) τ a z) (Projection.rate n τ a z)
      (fun j => (q.site j).card) where
  connected := active_connected
  size _ _ := le_rfl
  touch i j hij := nearby ha' ht (room hs hn hh) (x := i) (y := j) z hij
  moved j hj x hx := by
    obtain ⟨y,hy,hd⟩ := (q.move j hj).located hn hA (q.inside j hj) hx
    refine ⟨y,hy,?_⟩
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have h := nearby ha' ht (room hs hn hh) (x := x) (y := y) z
      (hd.trans (div_le_div_of_nonneg_left ha hn' (by linarith)))
    rw [Real.dist_eq] at h
    change Projection.rate n τ a z y ≤ Projection.rate (n*b) τ a z x + 1/8
    linarith [(abs_le.mp h).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
