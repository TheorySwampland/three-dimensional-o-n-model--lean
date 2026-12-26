module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.History

/-! Replacing the phases preserves the spin interaction left over after
subtracting the two Gaussian costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Plane (place place_other spinProj_place)
open scoped InnerProductSpace

variable {a b c d : Fin N}

theorem coord_place (hab : a ≠ b) (σ : V → Spin N) (θ : V → Circle) (i : V) :
    coord a b (place hab σ θ i) = (‖coord a b (σ i)‖ : ℂ) * θ i := by
  have he : discRadius (spinProj a b (σ i)) = ‖coord a b (σ i)‖ :=
    (sq_eq_sq₀ (discRadius_nonneg _) (norm_nonneg _)).mp
      ((discRadius_sq _).trans (norm_coord_sq hab _).symm)
  rw [place, coord_joinSpin, he]

theorem coord_other (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (σ : V → Spin N) (θ : V → Circle) (i : V) :
    coord c d (place hab σ θ i) = coord c d (σ i) := by
  rw [coord, place_other _ _ _ _ _ hca hcb, place_other _ _ _ _ _ hda hdb]
  rfl

theorem exterior_place (hab : a ≠ b) (σ : V → Spin N) (θ : V → Circle) (i j : V) :
    ⟪(place hab σ θ i).val, (place hab σ θ j).val⟫_ℝ -
      ‖coord a b (place hab σ θ i) + coord a b (place hab σ θ j)‖ ^ 2 / 2 =
    ⟪(σ i).val,(σ j).val⟫_ℝ - ‖coord a b (σ i) + coord a b (σ j)‖ ^ 2 / 2 := by
  rw [inner_split hab, inner_split hab (σ i), spinProj_place, spinProj_place]
  simp only [Complex.sq_norm, Complex.normSq_add]
  simp only [Complex.normSq_eq_norm_sq,
    norm_coord_sq hab, spinProj_place]
  ring

variable (G : Graph N V E)

theorem A_pose (σ : V → Spin N) (θ : Bool → V → Circle) (i : V) (p : Bool) :
    G.A (G.pose σ θ) i p = (‖G.A σ i p‖ : ℂ) * θ p i := by
  cases p <;> simp only [Graph.A, Graph.pose, Bool.false_eq_true, ↓reduceIte]
  · rw [coord_place, coord_other G.axes.ab G.axes.ac.symm G.axes.bc.symm
      G.axes.ad.symm G.axes.bd.symm]
  · rw [coord_other G.axes.cd G.axes.ac G.axes.ad G.axes.bc G.axes.bd, coord_place]

theorem exterior_pose (σ : V → Spin N) (θ : Bool → V → Circle) (e : E) :
    G.exterior (G.pose σ θ) e = G.exterior σ e := by
  have ha := exterior_place G.axes.ab σ (θ true) (G.u e) (G.v e)
  have hc := exterior_place G.axes.cd (place G.axes.ab σ (θ true)) (θ false) (G.u e) (G.v e)
  simp only [coord_other G.axes.ab G.axes.ac.symm G.axes.bc.symm G.axes.ad.symm G.axes.bd.symm] at hc
  simp only [Graph.exterior, Graph.pose, Fintype.sum_bool, Graph.A, Bool.false_eq_true,
    ↓reduceIte, coord_other G.axes.cd G.axes.ac G.axes.ad G.axes.bc G.axes.bd]
  linarith only [congrArg (G.β * ·) ha, congrArg (G.β * ·) hc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
