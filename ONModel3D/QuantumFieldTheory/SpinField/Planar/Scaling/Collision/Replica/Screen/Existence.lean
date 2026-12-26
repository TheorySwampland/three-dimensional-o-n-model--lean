module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Definition

/-! A common kernel for the estimates of stress/ring.md. Maximize over
both layers of the endpoints, so exchanging the endpoints leaves the
kernel unchanged. The full double graph already dominates the original
graph and each of the two single perturbations by monotonicity. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E]

namespace Screen

section Layers

variable {L : Type} [Fintype L] [Nonempty L] (G : Graph (L × I) E)

/-- The largest response between any two copies of the specified sites. -/
private def envelope (i j : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : L × L => response G 1 (p.1,i) (p.2,j)

private theorem le_envelope (i j : L × I) :
    response G 1 i j ≤ envelope G i.2 j.2 :=
  Finset.le_sup' (fun p : L × L => response G 1 (p.1,i.2) (p.2,j.2))
    (Finset.mem_univ (i.1,j.1))

private theorem envelope_symm (i j : I) : envelope G i j = envelope G j i := by
  have h (x y : I) : envelope G x y ≤ envelope G y x := by
    refine Finset.sup'_le _ _ fun p _ => ?_
    rw [response_comm]
    exact le_envelope G (p.2,y) (p.1,x)
  exact le_antisymm (h i j) (h j i)

end Layers

private theorem smaller (g : Graph I E) {r s : I → ℝ} (hr : 0 ≤ r) (hs : r ≤ s)
    (i j : Bool × I) :
    response (double g r hr) 1 i j ≤ response (double g s (hr.trans hs)) 1 i j := by
  rw [response_one,response_one,XY.fourier_eq,XY.fourier_eq]
  exact XY.comparison _ (double g r hr).nonneg (double_mono g hr hs) _ _ _

private theorem step_max (g : Graph I E) (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (J : I → I → ℝ)
    (hd : ∀ x y, response (double g (v+w) (add_nonneg hv hw)) 1 x y ≤ J x.2 y.2)
    (ht : ∀ x y, response (Star.star g v w hv hw) 1 x y ≤ J x.2 y.2)
    (i j : I) :
    max (envelope (double g (v+w) (add_nonneg hv hw)) i j)
        (envelope (Star.star g v w hv hw) i j) ≤
      response g 1 i j + ∑ k, response g 1 i k * (v+w) k * J k j := by
  have hp (k : I) : 0 ≤ response g 1 i k * (v+w) k :=
    mul_nonneg (response_nonneg _ _ _ _) (add_nonneg (hv k) (hw k))
  refine max_le (Finset.sup'_le _ _ fun p _ => ?_) (Finset.sup'_le _ _ fun p _ => ?_)
  · refine (chain g (v+w) (add_nonneg hv hw) (p.1,i) (p.2,j)).trans (add_le_add ?_ ?_)
    · split
      · exact le_rfl
      · exact response_nonneg _ _ _ _
    · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (hd (!p.1,k) (p.2,j)) (hp k)
  · refine (Star.le_peak g v w hv hw (p.1,i) (p.2,j)).trans
      ((Star.peak_le g v w hv hw i (p.2,j)).trans (add_le_add le_rfl ?_))
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun l _ => ht (l,k) (p.2,j)) (hp k)

end Screen

open Screen

theorem exists_screen (g : Graph I E) (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∃ J, Screen g v w hv hw J := by
  let G := double g (v+w) (add_nonneg hv hw)
  let T := Star.star g v w hv hw
  let J := fun i j => max (envelope G i j) (envelope T i j)
  have hd (x y : Bool × I) : response G 1 x y ≤ J x.2 y.2 :=
    (le_envelope G x y).trans (le_max_left _ _)
  have ht (x y : Star.Node × I) : response T 1 x y ≤ J x.2 y.2 :=
    (le_envelope T x y).trans (le_max_right _ _)
  have hb (i j : I) : response g 1 i j ≤ J i j := by
    have h := smaller g le_rfl (add_nonneg hv hw) (true,i) (true,j)
    rw [response_zero,ite_eq_left rfl] at h
    exact h.trans (hd _ _)
  refine ⟨J,⟨⟨fun i j => (response_nonneg g 1 i j).trans (hb i j),?_,
    Screen.step_max g v w hv hw J hd ht⟩,hb,hd,ht,?_,?_⟩⟩
  · intro i j
    exact congrArg₂ max (envelope_symm G i j) (envelope_symm T i j)
  · exact fun x y => (smaller g hw (le_add_of_nonneg_left hv) x y).trans (hd x y)
  · exact fun x y => (smaller g hv (le_add_of_nonneg_right hw) x y).trans (hd x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
