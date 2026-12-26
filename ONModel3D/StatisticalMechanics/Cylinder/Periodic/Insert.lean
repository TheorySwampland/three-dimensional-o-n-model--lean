module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Observe
import Mathlib.Tactic

/-! Continuous tests of two layers of a periodic chain. The outgoing
and returning arcs have independent interior variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory FixedCenter
open FixedCenter.Large.Cylinder (power)
open FixedCenter.Large.Charge (ring)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (K : C(X × X, ℂ)) (μ : Measure X) [IsProbabilityMeasure μ]

theorem insert_ring (j k : ℕ) (g : C(X × X,ℂ)) :
    (∫ s : Fin (k+j+2) → X, g (s 0,s (mark j k).succ) * ring K (k+j+1) s
      ∂Measure.pi (fun _ => μ)) =
      ∫ x, ∫ y, g (x,y) * power μ K j (x,y) * power μ K k (y,x) ∂μ ∂μ := by
  have hc : Continuous fun s : Fin (k+j+2) → X =>
      g (s 0,s (mark j k).succ) * ring K (k+j+1) s :=
    (g.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))).mul
      (Large.Charge.continuous_ring _ _)
  rw [Large.Charge.integral_cons _ hc]
  refine integral_congr_ae <| ae_of_all _ fun x => ?_
  simp only [Fin.cons_zero,Fin.cons_succ,ring_walk]
  exact integral_observe K μ ⟨fun y => g (x,y),
    g.continuous.comp (continuous_const.prodMk continuous_id)⟩ j k x x

variable {N L : ℕ+}

theorem read_layers (j k : ℕ) (σ : T (k+j+2) L → Spin N) :
    read (j+1) σ = (layers σ 0,layers σ (mark j k).succ) := by
  have hi : ((j+1:ℕ) : ZMod (k+j+2)) = (mark j k).succ :=
    Fin.natCast_eq_mk (show j+1 < k+j+2 by omega)
  rw [read,hi]
  rfl

theorem integral_insert (β : ℝ) (j k : ℕ) (g : C(Layer N L × Layer N L,ℂ)) :
    (∫ σ, g (read (j+1) σ) *
        (PhaseDiagram.torusWeight β (Large.prismMap (k+j+2) L.val) σ : ℂ)
      ∂PhaseDiagram.spinProduct N (T (k+j+2) L)) =
    ∫ x, ∫ y, g (x,y) * Spectral.power N L β (j+1) (x,y) * Spectral.power N L β (k+1) (y,x)
        ∂Vacuum.law N L ∂Vacuum.law N L := by
  have h := integral_ring β (k+j) (fun s => g (s 0,s (mark j k).succ))
  simp only [read_layers]
  exact h.trans (insert_ring _ _ j k g)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
