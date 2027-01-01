module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radii and common envelope are independent of the individual
positive source. All costs therefore apply to any family with one majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage

open Critical Filter MeasureTheory Real Metric Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Shade (amount amount_pos limit limit_pos rest Bounds)
open Cylinder (center)
open scoped Topology Pointwise ComplexOrder InnerProductSpace

variable {Δ A q t s : ℝ} {w p : ℂ}

variable {Q : FieldLaw 2} {c : ℝ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x y : H}
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {C B D : ℝ}


open Refined.Removal (Pays order radius localize)

theorem exterior_family {F : ℕ → Point 2 → ℝ} {x : ℕ → H}
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hq : Removal.Order Δ q) (h : ∀ n, Upper (3-Δ) A (F n)) (hA : 0 < A) (ht : 0 < t)
    (ha : Supply.Available hu G j A (t*6)) (hp : ∀ n, Pays hu G j (F n) (x n) A (t*10)) :
    ∃ C B, 0 ≤ C ∧ 0 ≤ B ∧ Exterior (placed (planeNet G.net) t) G.vacuum x C B q := by
  obtain ⟨C,B,hC,hB,hb⟩ := ha
  let D := max C (Scaled.fee (t*10) Δ A)
  refine ⟨D,B*(t*100)^(2*Δ),hC.trans (le_max_left ..),by positivity,?_⟩
  filter_upwards [order hq hΔ.2 hA ht] with s hs p hP n
  obtain ⟨hs,hs',hR,h₁,h₂,h₃⟩ := hs
  have hw : ‖t • p‖ ≤ t*6 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hP).le ht.le
  let R := radius t s
  let z := center (t • p) R
  have k : Upper (3-Δ) A (rest (F n) z (8*R)) := Cylinder.upper (h n) _ _
  obtain ⟨Y,hY⟩ := k.reads hu ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hy := hY.exp_mem hΔ hg k hA
  obtain ⟨y,hx,hn,hf,hv⟩ := hb hw (show 0 < R by unfold R radius; positivity) hR k
    (Cylinder.outside (F n) _ _) hY hy
  obtain ⟨hm,hm'⟩ := hp n (h₃ _ hw) (rpow_pos_of_pos hs q) h₁ h₂ hY hy
  obtain ⟨u,hΩ,hu',hk⟩ := hf.exists_motion
  refine ⟨_,y,hx,hn,⟨u,hΩ,hu',fun _ => hk _⟩,localize ht hq hs hs' hC (le_max_left ..) hB hv,hm,?_⟩
  have he : placed (planeNet G.net) t (ball 0 10) = planeNet G.net (ball 0 (t*10)) := by
    change planeNet G.net (t • ball 0 10) = _
    rw [smul_ball ht.ne',Real.norm_of_nonneg ht.le,smul_zero]
  rw [he]
  exact hm'.mono le_rfl (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
