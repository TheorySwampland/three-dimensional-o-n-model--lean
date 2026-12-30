module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Amplify
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Vacuum
import Mathlib.Tactic.FinCases

/-! The off-diagonal vacuum terms give cyclicity on both sides,
without requiring cyclicity of the original test vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Relative (Slot Regular)
open scoped Topology InnerProductSpace Real

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Slot H K) {M : VonNeumannAlgebra H} {x Ω : H} {a b s : ℝ}

theorem scaled_cyclic (h : Cyclic M x) (ha : a ≠ 0) : Cyclic M (a • x) := by
  intro y
  refine closure_mono ?_ (h y)
  rintro _ ⟨T,rfl⟩
  refine ⟨⟨((a⁻¹:ℝ):ℂ) • T.val,M.toStarSubalgebra.smul_mem T.property _⟩,?_⟩
  change ((a⁻¹:ℝ):ℂ) • T.val (a • x) = _
  rw [Complex.coe_smul,ContinuousLinearMap.map_smul_of_tower,inv_smul_smul₀ ha]

theorem scaled_space (M : VonNeumannAlgebra H) (Ω : H) (ha : a ≠ 0) :
    localSpace M (a • Ω) = localSpace M Ω := by
  have h (y : H) (b : ℝ) : localSpace M (b • y) ≤ localSpace M y := by
    intro z hz
    refine closure_minimal ?_ (localSpace M y).isClosed hz
    rintro _ ⟨A,hA,hA',rfl⟩
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact (localSpace M y).smul_mem b (selfAdjoint_mem hA hA' y)
  exact le_antisymm (h _ _) (by simpa only [inv_smul_smul₀ ha] using h (a • Ω) a⁻¹)

theorem left_last (i : Fin 2) (T : H →L[ℂ] H) :
    S.left i 1 T (mixed S x Ω s) = S.put i 0 (T (s • Ω)) := by
  simp [mixed,off,map_add,ContinuousLinearMap.map_smul_of_tower,S.left_put]

theorem left_first (i : Fin 2) (T : H →L[ℂ] H) :
    S.left i 0 T (mixed S x Ω s) = S.put i 0 (T x) + S.put i 1 (T (s • Ω)) := by
  simp [mixed,off,map_add,ContinuousLinearMap.map_smul_of_tower,S.left_put]

theorem mixed_cyclic (h : Cyclic M Ω) (x : H) (hs : 0 < s) :
    Cyclic (S.rows M) (mixed S x Ω s) := by
  let y := mixed S x Ω s
  let D := complexOrbit (S.rows M) y
  have hD : (D : Set K) = range fun T : S.rows M => T.val y := by
    ext z
    constructor
    · rintro ⟨T,hT,rfl⟩
      exact ⟨⟨T,hT⟩,rfl⟩
    · rintro ⟨T,rfl⟩
      exact ⟨T.val,T.property,rfl⟩
  have hc := scaled_cyclic h hs.ne'
  have hi (i : Fin 2) (z : H) : S.put i 0 z ∈ D.topologicalClosure := by
    change S.put i 0 z ∈ closure (D : Set K)
    rw [hD]
    exact S.put_closure hc (fun T hT => ⟨⟨_,S.left_mem hT i 1⟩,left_last S i T⟩) z
  refine S.cyclic_of_put fun i k z => ?_
  rw [← hD]
  change S.put i k z ∈ D.topologicalClosure
  fin_cases k
  · exact hi i z
  change z ∈ (S.put i 1) ⁻¹' (D.topologicalClosure : Set K)
  refine closure_minimal ?_ (D.isClosed_topologicalClosure.preimage (S.put i 1).continuous) (hc z)
  rintro _ ⟨T,rfl⟩
  have hm : S.left i 0 T.val (mixed S x Ω s) ∈ D.topologicalClosure :=
    D.le_topologicalClosure ⟨_,S.left_mem T.property i 0,rfl⟩
  rw [left_first] at hm
  have ht := D.topologicalClosure.sub_mem hm (hi i (T.val x))
  rwa [add_sub_cancel_left] at ht

theorem diagonal (h : StandardAt M Ω) : Regular M Ω Ω := ⟨h.1,h.2,h.1,h.2⟩

theorem regular (h : StandardAt M Ω) (x : H) (hs : 0 < s) :
    Regular (S.rows M) (sample S x Ω s) (reference S Ω) where
  first := scaled_cyclic (mixed_cyclic S h.1 x hs) (scale_pos s).ne'
  first' := by
    rw [← S.flip_rows,← flip_sample]
    exact scaled_cyclic (mixed_cyclic S.flip h.2 x hs) (scale_pos s).ne'
  last := scaled_cyclic (S.cyclic (diagonal h)) unit_pos.ne'
  last' := scaled_cyclic (S.cyclic' (diagonal h)) unit_pos.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance
