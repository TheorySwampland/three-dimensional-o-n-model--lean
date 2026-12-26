module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Pose

/-! Erasing the angular coordinates while retaining both radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open Large.Plane (place place_other)
open Four.Stream
open Four.Normal (parts)
variable (G : Graph N V E) {s : ℝ}


theorem norm_pose (σ : V → Spin N) (θ : Bool → V → Circle) (i : V) (p : Bool) :
    ‖G.A (G.pose σ θ) i p‖ = ‖G.A σ i p‖ := by
  rw [Film.A_pose,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    Circle.norm_coe,mul_one]

theorem outside (σ : V → Spin N) (θ : Bool → V → Circle) (i : V)
    (k : Fin N) (ha : k ≠ G.a) (hb : k ≠ G.b) (hc : k ≠ G.c) (hd : k ≠ G.d) :
    (G.pose σ θ i).val k = (σ i).val k := by
  rw [Graph.pose,place_other _ _ _ _ _ hc hd,place_other _ _ _ _ _ ha hb]

theorem pose_pose (σ : V → Spin N) (θ η : Bool → V → Circle) :
    G.pose (G.pose σ θ) η = G.pose σ η := by
  funext i
  apply Subtype.ext
  have h (p) : G.A (G.pose (G.pose σ θ) η) i p = G.A (G.pose σ η) i p := by
    rw [Film.A_pose,norm_pose,Film.A_pose]
  ext k
  by_cases ha : k = G.a
  · subst k
    simpa [Graph.A,coord] using congrArg Complex.re (h true)
  by_cases hb : k = G.b
  · subst k
    simpa [Graph.A,coord] using congrArg Complex.im (h true)
  by_cases hc : k = G.c
  · subst k
    simpa [Graph.A,coord] using congrArg Complex.re (h false)
  by_cases hd : k = G.d
  · subst k
    simpa [Graph.A,coord] using congrArg Complex.im (h false)
  rw [outside _ _ _ _ _ ha hb hc hd,outside _ _ _ _ _ ha hb hc hd,
    outside _ _ _ _ _ ha hb hc hd]

theorem clear_clear (p : Profile N V E) : clear G (clear G p) = clear G p := by
  simp only [clear,pose_pose]

theorem rates_clear (s : ℝ) (p : Profile N V E) :
    Word.rates G s (clear G p) = Word.rates G s p := by
  funext e
  simp only [Word.rates,Graph.branchRate,Leaf.strength,Graph.α,clear,norm_pose]

theorem clear_shot {p : Profile N V E} (hp : Positive p) (θ : Table V E → Circle) :
    clear G (Graph.visible (G.shot p θ)) = clear G p := by
  have hc (i) : ‖(G.shot p θ).1.2 i‖ = p.1.2 i := by
    simp only [Graph.shot,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (hp.1 i).le]
  have ht (i) : ‖(G.shot p θ).2 i‖ = p.2 i := by
    simp only [Graph.shot,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (hp.2 i).le]
  simp only [Graph.visible,hc,ht]
  simp only [clear,Graph.shot,pose_pose]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View
end
