module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridCost

/-! Assemble the signed product-window trial from single-copy
measurements. The linear reading is the continuum integral of the
difference of placements. Where the tensor weight vanishes, no
single-copy convergence is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Critical Collision Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Diagonal (Positions)
open scoped Topology

variable {ν : State} {t : ℝ} {u : ℕ → ℕ} {m : ℕ} {K : Fin m → Set (Point 2)}
    {d : Marking ν t u} {j : Fin 3} {T : ℕ → Grid K}
    {l : Fin m → Bool} {b : ℕ → ℝ} {w : Fin m → Point 2 → ℝ}
    {S B v : ℝ} {f : Position m → Layer} {X Y : Positions (Fin m) → Layer}

/-- Integrated linear coefficient used by the derivative stencil. -/
def read (K : Fin m → Set (Point 2)) (w : Fin m → Point 2 → ℝ)
    (f : Position m → Layer) : ℝ :=
  ∫ x, product w x * Layer.placement (f x) (f x) ∂domain K

theorem trial_of_layers (hS : 1 ≤ S) (hk : ∀ i, IsCompact (K i))
    (hw : ∀ i, Continuous (w i)) (hs : ∀ i x, x ∉ K i → w i x = 0)
    (hl : ∀ x ∈ support K, Layer.Limit
      (fun y : ℕ × Position m => singleLayer d j T l b y.1 y.2)
      (atTop ×ˢ 𝓝[support K] x) (f x))
    (hd : Dominated d j T l b w)
    (hp : ∀ z, weight w z ≠ 0 → (∀ i, 0 < Diagonal.gap z i) →
      Layer.Limit (fun n => differenceLayer d j T l b n z) atTop (X z) ∧
      Layer.Limit (fun n => sumLayer d j T l b n z) atTop (Y z))
    (he : Estimates K w X Y S B v) :
    Nonempty (Trial d S B v (read K w f)) := by
  obtain ⟨Δ,q,M,D,C,hΔ,hq,hq',hM,hC,hB,hfar,hnear⟩ := he
  have hi (n : ℕ) (i : Fin m) : IntegrableOn (normalized b w n i) (K i) :=
    ContinuousOn.integrableOn_compact (hk i)
      ((continuous_const.mul (hw i)).continuousOn)
  refine ⟨trial d j T l (normalized b w)
    (g := fun z => Layer.mixed (weight w z) (X z) (Y z))
    hk hi (fun n i x hx => by simp only [normalized,hs i x hx,mul_zero])
    (line_limit hw hl) hd.lattice ?_ ?_⟩
  · intro z hz
    by_cases hw' : weight w z = 0
    · unfold weight at hw'
      simp only [replica_eq,Layer.mixed,weight,hw',zero_mul]
      exact tendsto_const_nhds
    exact replica_limit (X := X) (Y := Y) w (hp z hw' hz).1 (hp z hw' hz).2
  · exact ⟨Δ,q,M,D,C,hΔ,hq,hq',hM,hC,hB,
      Diagonal.far_of_packet hS hfar,Diagonal.near_of_layer hS hnear⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature
