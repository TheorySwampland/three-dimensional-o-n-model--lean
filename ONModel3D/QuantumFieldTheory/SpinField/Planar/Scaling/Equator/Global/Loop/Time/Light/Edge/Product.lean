module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Sandwich
import Mathlib.Tactic.Choose

/-! # Both orders of the whole-plane product at a fixed spatial scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open scoped Matrix.Norms.L2Operator
open Ultra

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

theorem truncations (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K) :
    ∃ T : ℕ → Whole ν →L[ℂ] Whole ν, (∀ d, Fixed hν B K (T d)) ∧
      ∀ d, Truncates ν W i B K d X (T d) := by
  have he (d : ℕ) : ∃ T, Fixed hν B K T ∧ Truncates ν W i B K d X T := by
    obtain ⟨N,hN,hr⟩ := row_reduced hW hX hK d
    obtain ⟨M,hM,ha⟩ := actual hν i hW N hN
    exact ⟨digit hν (block d B) M,⟨d,M,hM,rfl⟩,N,hN,hr,ha⟩
  choose T hT ht using he
  exact ⟨T,hT,ht⟩

theorem row_chain (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hY : rowOutside W Y i B) :
    rowWeak ν W i (chain Y X) = rowWeak ν W i Y * rowWeak ν W i X := by
  obtain ⟨K,hK⟩ := X.property
  obtain ⟨T,hT,h⟩ := truncations hν hW hX hK
  have hl := truncated_weak hν hW hK h (fun d => Fixed.bound hν (hT d))
  apply Coarse.ext ν
  intro a z b w
  have hp := hl ((rowWeak ν W i Y).adjoint (atom ν z)) (atom ν w)
  simp only [ContinuousLinearMap.adjoint_inner_left] at hp
  exact tendsto_nhds_unique (truncated_exterior hν hW hK h hY z w) hp

theorem dagger_chain (X Y : operators Wave.Layer) :
    Recover.dagger (chain X Y) = chain (Recover.dagger Y) (Recover.dagger X) := by
  apply Subtype.ext
  funext p
  exact star_mul (X.val p) (Y.val p)

private theorem reverse_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T X Y : H →L[ℂ] H) (h : star T = star Y * star X) : T = X * Y := by
  apply star_injective
  rw [star_mul]
  exact h

theorem row_chain_reverse (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hY : rowOutside W Y i B) :
    rowWeak ν W i (chain X Y) = rowWeak ν W i X * rowWeak ν W i Y := by
  have h := row_chain hν hW (rowOn_dagger hX) (rowOutside_dagger hY)
  rw [← dagger_chain,Heat.rowWeak_dagger,Heat.rowWeak_dagger,Heat.rowWeak_dagger] at h
  exact reverse_adjoint (H := Whole ν) _ _ _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
