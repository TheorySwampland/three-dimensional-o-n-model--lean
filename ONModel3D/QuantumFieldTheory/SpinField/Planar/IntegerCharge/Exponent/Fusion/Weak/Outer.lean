module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Collision
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Drift

/-! For each displaced outer endpoint the old and new positions
coalesce away from the origin. The two resulting collision estimates
control the change of the outer pair, at the original inner scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {ι : Type*} {l : Filter ι} {X Y Y' : ι → Pair} {a : ι → ℝ} {P Q : Pair} {v : ℝ}

theorem outer (h : Quad.Data ν S z μ Δ α) (ha : Tendsto a l (𝓝[>] 0))
    (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q)) (hy' : Tendsto Y' l (𝓝 Q))
    (h₁ : Q.1 ≠ 0) (h₂ : Q.2 ≠ 0)
    (hm : Tendsto (fun i => Ordered.m ν z α (a i) (X i) (Y i)) l (𝓝 v)) :
    Tendsto (fun i => Ordered.m ν z α (a i) (X i) (Y' i)) l (𝓝 v) := by
  obtain ⟨h0,hp⟩ := tendsto_nhdsWithin_iff.mp ha
  have hu : Tendsto (fun i => a i • X i) l (𝓝 (0 : Pair)) := by
    simpa only [zero_smul] using h0.smul hx
  have hw : ∀ᶠ i in l, 0 ≤ a i ^ (-α) :=
    hp.mono fun _ hi => Real.rpow_nonneg (le_of_lt hi) _
  have hc : Quad.Cross (0 : Pair).1 (0 : Pair).2 Q.1 Q.2 :=
    ⟨h₁.symm,h₂.symm,h₁.symm,h₂.symm⟩
  exact Weak.change h hw hu hy hy' hc hm
    (near_zero h ha hx (hy.fst_nhds.prodMk_nhds hy'.fst_nhds) h₁ h₁ (.inr rfl))
    (near_zero h ha hx (hy.snd_nhds.prodMk_nhds hy'.snd_nhds) h₂ h₂ (.inr rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
