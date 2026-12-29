module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Row.Image
import Mathlib.Tactic.Choose

/-! # A single fixed-digit matrix for all inputs along a row -/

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

variable {B : Finset Sweep.Site} {i : ℕ} {W : Ultrafilter (ℕ × ℕ)}
  {X : Ultra.operators Wave.Layer} {K : ℝ}

theorem row_reduced (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K) (d : ℕ) :
    ∃ N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ,
      (∀ q, ‖N q‖ ≤ K) ∧ ∀ᶠ q in W,
        Reduced B d (i,q) K (X.val (i,q)) (Coarse.act (block d B) (N q) (i,q)) := by
  classical
  let T (q : ℕ × ℕ) (N : Matrix (Row (block d B)) (Row (block d B)) ℂ) :=
    Reduced B d (i,q) K (X.val (i,q)) (Coarse.act (block d B) N (i,q))
  have he : ∀ᶠ q : ℕ × ℕ in W, ∃ N, ‖N‖ ≤ K ∧ T q N := by
    filter_upwards [hX,(digits_row hW).eventually (eventually_ge_atTop d)] with q hq hd
    obtain ⟨hs,M,hM⟩ := hq
    have hb := hK (i,q)
    rw [hM,norm_onRegion] at hb
    unfold T
    rw [hM]
    exact reduced (p := (i,q)) hd hs M hb
  have hh (q : ℕ × ℕ) : ∃ N, ‖N‖ ≤ K ∧ ((∃ N, ‖N‖ ≤ K ∧ T q N) → T q N) := by
    by_cases h : ∃ N, ‖N‖ ≤ K ∧ T q N
    · obtain ⟨N,hN,ht⟩ := h
      exact ⟨N,hN,fun _ => ht⟩
    exact ⟨0,by rw [norm_zero]; exact (norm_nonneg _).trans (hK (i,q)),fun h' => (h h').elim⟩
  choose N hn hn' using hh
  exact ⟨N,hn,he.mono hn'⟩

theorem rowImage_eq (hν : IsFreeBoundaryState betaChi ν) (X : Ultra.operators Wave.Layer)
    (i : ℕ) (x : Whole ν) (q : ℕ × ℕ) :
    rowImage hν X i x q = back hν (i,q) (X.val (i,q) (restrict ν (i,q) x)) := rfl

theorem row_back (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hK : ∀ p, ‖X.val p‖ ≤ K) {s : Finset Bit} (z : Row s)
    {d : ℕ} (hd : ∀ j ∈ s, j.2 < d)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hN : ∀ q, ‖N q‖ ≤ K)
    (h : ∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Coarse.act (block d B) (N q) (i,q))) :
    ∀ᶠ q in W, ‖rowImage hν X i (atom ν z) q -
      back hν (i,q) (Coarse.act (block d B) (N q) (i,q) (restrict ν (i,q) (atom ν z)))‖ ≤
        2*K*‖restrict ν (i,q) (atom ν z) - sampleAtom (i,q) z‖ + 4*K*budget B d := by
  filter_upwards [h,eventually_bits hW s i] with q hq hs
  have hk := (norm_nonneg _).trans (hN q)
  rw [rowImage_eq]
  have hh := Reduced.back hν hk hq (smooth_cylinder hs z hd)
  exact back_replace hν (i,q) (X.val (i,q)) (Coarse.act (block d B) (N q) (i,q))
    (hK (i,q)) ((Coarse.act_bound (N q) (i,q)).trans (hN q))
    (restrict ν (i,q) (atom ν z)) (sampleAtom (i,q) z) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
