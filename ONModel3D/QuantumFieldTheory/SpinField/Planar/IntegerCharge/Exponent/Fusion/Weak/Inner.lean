module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Collision
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Drift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Small

/-! Exchange the pairs so that the outer pair supplies the anchor.
Each error then joins the old and new locations of one inner leg,
which have the same limit even before scaling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter QFTInfra.Foundation
open Estimate (Pair)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} {X X' Y : ι → Pair} {P Q : Pair} {v : ℝ}

private theorem swap_inner (h : Quad.Data ν S z μ Δ α) (ha : Tendsto a l (𝓝[>] 0))
    (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q)) (h₁ : Q.1 ≠ 0) (h₂ : Q.2 ≠ 0) :
    (fun i => Ordered.m ν z α (a i) (X i) (Y i)) =ᶠ[l]
      (fun i => (a i)^(-α) * Ordered.value ν z (Y i) (a i • X i)) := by
  obtain ⟨r, hr, he⟩ := away ha hx hy h₁ h₂
  filter_upwards [he] with i hi
  exact congrArg ((a i)^(-α) * ·) (Quad.swap h (hi.cross hr))

private theorem inner_error (h : Quad.Data ν S z μ Δ α) (ha : Tendsto a l (𝓝[>] 0))
    {x : Point 2} (hx : Tendsto X l (𝓝 (x,x))) (hy : Tendsto Y l (𝓝 Q))
    (h₁ : Q.1 ≠ 0) (h₂ : Q.2 ≠ 0) :
    Tendsto (fun i => (a i)^(-α) * Ordered.value ν z (Y i) (a i • X i)) l (𝓝 0) :=
  (near_zero h ha hx hy h₁ h₂ (.inl rfl)).congr' (swap_inner h ha hx hy h₁ h₂)

theorem inner (h : Quad.Data ν S z μ Δ α) (ha : Tendsto a l (𝓝[>] 0))
    (hx : Tendsto X l (𝓝 P)) (hx' : Tendsto X' l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q))
    (h₁ : Q.1 ≠ 0) (h₂ : Q.2 ≠ 0)
    (hm : Tendsto (fun i => Ordered.m ν z α (a i) (X i) (Y i)) l (𝓝 v)) :
    Tendsto (fun i => Ordered.m ν z α (a i) (X' i) (Y i)) l (𝓝 v) := by
  obtain ⟨hz, hp⟩ := tendsto_nhdsWithin_iff.mp ha
  have hw : ∀ᶠ i in l, 0 ≤ (a i)^(-α) :=
    hp.mono fun _ hi => Real.rpow_nonneg (le_of_lt hi) _
  have ht : Tendsto (fun i => a i • X i) l (𝓝 (0 : Pair)) := by
    simpa only [zero_smul] using hz.smul hx
  have ht' : Tendsto (fun i => a i • X' i) l (𝓝 (0 : Pair)) := by
    simpa only [zero_smul] using hz.smul hx'
  have hc : Quad.Cross Q.1 Q.2 (0 : Pair).1 (0 : Pair).2 := ⟨h₁, h₁, h₂, h₂⟩
  have hs := hm.congr' (swap_inner h ha hx hy h₁ h₂)
  refine (Weak.change h hw hy ht ht' hc hs ?_ ?_).congr' (swap_inner h ha hx' hy h₁ h₂).symm
  · exact inner_error h ha (hx.fst_nhds.prodMk_nhds hx'.fst_nhds) hy h₁ h₂
  exact inner_error h ha (hx.snd_nhds.prodMk_nhds hx'.snd_nhds) hy h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
