module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Definition

/-! The weighted Gaussian estimate gives the fourth moments of both
pre-replacement radii under the true mesh tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ β B K : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

theorem center (h : Radial.Control G t m Δ i.1) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) :
    Integrable (fun ω => ‖ω.1.2 (i.1,true)‖^4) (Tilted.law G t m Δ) ∧
      (∫ ω, ‖ω.1.2 (i.1,true)‖^4 ∂Tilted.law G t m Δ) ≤ fourth G.β := by
  have hh := Buffer.weighted_center G.pos h.size hm (by norm_num : (-1:ℝ) < 4) true
  let F (x : Window.Sample m) := ‖x.1 true‖ ^ (4:ℝ)
  have he : Radial.Test F := fun x y hxy => by dsimp only [F]; rw [hxy.1]
  have hs := h.estimate (f := F) (by unfold F; fun_prop)
    (fun _ => by unfold F; positivity) he hh.1
  have ha := And.intro hs.1 (hs.2.trans hh.2)
  simp only [F, Real.rpow_ofNat] at ha
  exact ha

theorem leaf (h : Radial.Control G t m Δ i.1) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (j : Fin m) :
    Integrable (fun ω => G.T ω.1 (Polar.time Δ j) (Mesh.X ω.2 (j.val+1)) true i ^ 4)
      (Tilted.law G t m Δ) ∧
    (∫ ω, G.T ω.1 (Polar.time Δ j) (Mesh.X ω.2 (j.val+1)) true i ^ 4
      ∂Tilted.law G t m Δ) ≤ fourth G.β := by
  have hh := Buffer.weighted_leaf G.pos h.size hm (by norm_num : (-1:ℝ) < 4) (i.2,true) j
  let F (x : Window.Sample m) := ‖x.2 (i.2,true) j‖ ^ (4:ℝ)
  have he : Radial.Test F := fun x y hxy => by dsimp only [F]; rw [hxy.2]
  have hs := h.estimate (f := F) (by unfold F; fun_prop)
    (fun _ => by unfold F; positivity) he hh.1
  have ha := And.intro hs.1 (hs.2.trans hh.2)
  simp only [F, Real.rpow_ofNat] at ha
  exact ha

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old
end
