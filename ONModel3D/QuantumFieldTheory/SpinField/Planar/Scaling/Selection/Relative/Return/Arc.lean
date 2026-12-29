module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Arc.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A finite batch of real arc coordinates determines the common
quotient. Its linear left inverse also recovers limits of readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated

open Filter MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open scoped Topology

variable {ι : Type} {F : ι → MvPowerSeries ι ℝ} {M : ℕ}

/-- A fixed finite set of coordinates has a real linear reconstruction map. -/
theorem finite_coordinates [Fintype ι] (F : ι → MvPowerSeries ι ℝ) (M : ℕ) :
    ∃ k : ℕ, ∃ c : Fin k → Coordinate F M, ∃ L : (Fin k → ℝ) →ₗ[ℝ] Quotient F M,
      ∀ x, L (fun i => (c i).read x) = x := by
  classical
  let _ := Scalar.finite_ring F M
  let _ : FiniteDimensional ℝ (Quotient F M) :=
    Module.Finite.of_surjective (project F M).toLinearMap (project_surjective F M)
  let f : Coordinate F M → Quotient F M →ₗ[ℝ] ℝ := Coordinate.read
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    apply hx
    apply coordinate_ext
    intro c
    rw [map_zero]
    exact h _ ⟨c,rfl⟩
  obtain ⟨b,hb,hbspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
  choose c hc using hb
  let P := LinearMap.pi fun i => (c i).read
  have hP : LinearMap.ker P = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    have hz (i : _) : b i x = 0 := by
      rw [← hc i]
      exact congrFun (LinearMap.mem_ker.mp hx) i
    let E : Module.Dual ℝ (Module.Dual ℝ (Quotient F M)) := Module.Dual.eval ℝ _ x
    have hbker : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hz i)
    have hfx (j : Coordinate F M) : f j ∈ LinearMap.ker E :=
      hbker (by rw [hbspan,hspan]; trivial)
    exact (Submodule.mem_bot ℝ).mpr (coordinate_ext (fun j => by
      rw [map_zero]
      exact LinearMap.mem_ker.mp (hfx j)))
  obtain ⟨L,hL⟩ := P.exists_leftInverse_of_injective hP
  exact ⟨_,c,L,fun x => DFunLike.congr_fun hL x⟩

/-- Every real linear readout uses the same finite coordinates, with
weights independent of the point being read. -/
theorem coordinate_linearCombination {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} {c : Fin k → Coordinate F M}
    {L : (Fin k → ℝ) →ₗ[ℝ] Quotient F M}
    (hL : ∀ x, L (fun i => (c i).read x) = x) (φ : Quotient F M →ₗ[ℝ] V) :
    ∃ w : Fin k → V, ∀ x, φ x = ∑ i, (c i).read x • w i := by
  refine ⟨fun i => φ (L (Pi.single i 1)),fun x => ?_⟩
  let z := fun i => (c i).read x
  calc
    _ = φ (L z) := congrArg φ (hL x).symm
    _ = φ (L (∑ i, Pi.single i (z i))) := by rw [LinearMap.sum_single_apply]
    _ = _ := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : Pi.single i (z i) = z i • (Pi.single i 1 : Fin k → ℝ) := by
        simpa only [smul_eq_mul,mul_one] using (Pi.single_smul' i (z i) (1:ℝ))
      rw [hi,map_smul,map_smul]

theorem coordinate_weights {k : ℕ} {c : Fin k → Coordinate F M}
    {L : (Fin k → ℝ) →ₗ[ℝ] Quotient F M}
    (hL : ∀ x, L (fun i => (c i).read x) = x) (φ : Quotient F M →ₗ[ℝ] ℝ) :
    ∃ w : Fin k → ℝ, ∀ x, φ x = ∑ i, w i * (c i).read x := by
  obtain ⟨w,hw⟩ := coordinate_linearCombination hL φ
  exact ⟨w,fun x => by simpa only [smul_eq_mul,mul_comm] using hw x⟩

/-- A coordinatewise limit of realizable scalar readings has a unique
representative in the common arc quotient. -/
theorem coordinate_limit [Fintype ι] {X : Type} (l : Filter X) [NeBot l]
    (w : X → Quotient F M) (v : Coordinate F M → ℝ)
    (h : ∀ j, Tendsto (fun s => j.read (w s)) l (𝓝 (v j))) :
    ∃! x, ∀ j, j.read x = v j := by
  obtain ⟨k,c,L,hL⟩ := finite_coordinates F M
  let P := LinearMap.pi fun i => (c i).read
  let u (i : Fin k) := v (c i)
  have ht : Tendsto (fun s => P (w s)) l (𝓝 u) :=
    tendsto_pi_nhds.mpr fun i => h (c i)
  have hu : u ∈ LinearMap.range P :=
    (LinearMap.range P).isClosed_of_finiteDimensional.mem_of_tendsto ht
      (.of_forall fun s => ⟨w s,rfl⟩)
  obtain ⟨x,hx⟩ := hu
  have hx' (j : Coordinate F M) : j.read x = v j := by
    have hcont : Continuous (j.read.comp L) := LinearMap.continuous_of_finiteDimensional _
    have ht' := (hcont.tendsto u).comp ht
    rw [show (j.read.comp L) u = j.read x by
      rw [← hx]
      exact congrArg j.read (hL x)] at ht'
    have he (s : X) : (j.read.comp L) (P (w s)) = j.read (w s) :=
      congrArg j.read (hL (w s))
    exact tendsto_nhds_unique (ht'.congr he) (h j)
  exact ⟨x,hx',fun y hy => coordinate_ext fun j => (hy j).trans (hx' j).symm⟩

/-- Joint limits in every real coefficient of every stationary arc
are evaluations of a unique point of the common quotient. -/
theorem arc_limit [Fintype ι] {X : Type} (l : Filter X) [NeBot l]
    (w : X → Quotient F M)
    (v : ∀ n, n ≤ M → (QuotientRing ι F M →ₐ[ℝ] RealJet n) → RealJet n)
    (h : ∀ n (hn : n ≤ M) ψ k b,
      Tendsto (fun s => jetCoordinate n k b (evaluate hn ψ (w s))) l (𝓝 (jetCoordinate n k b (v n hn ψ)))) :
    ∃! x, ∀ n (hn : n ≤ M) ψ, evaluate hn ψ x = v n hn ψ := by
  let z (j : Coordinate F M) :=
    jetCoordinate j.order j.index j.imaginary (v j.order (Nat.le_of_lt_succ j.order.isLt) j.arc)
  obtain ⟨x,hx,_⟩ := coordinate_limit l w z fun j =>
    h j.order (Nat.le_of_lt_succ j.order.isLt) j.arc j.index j.imaginary
  have he (n) (hn : n ≤ M) (ψ) : evaluate hn ψ x = v n hn ψ := by
    apply jetCoordinate_ext
    intro k b
    exact hx ⟨⟨n,Nat.lt_succ_of_le hn⟩,ψ,k,b⟩
  exact ⟨x,he,fun y hy => ext fun n hn ψ => (hy n hn ψ).trans (he n hn ψ).symm⟩

/-- Apply arc recovery when the finite approximants are given before
taking the common quotient. -/
theorem arc_limit_project [Fintype ι] {X : Type} (l : Filter X) [NeBot l]
    (w : X → QuotientRing ι F M)
    (v : ∀ n, n ≤ M → (QuotientRing ι F M →ₐ[ℝ] RealJet n) → RealJet n)
    (h : ∀ n (hn : n ≤ M) ψ k b,
      Tendsto (fun s => jetCoordinate n k b (ψ (w s))) l (𝓝 (jetCoordinate n k b (v n hn ψ)))) :
    ∃! x, ∀ n (hn : n ≤ M) ψ, evaluate hn ψ x = v n hn ψ := by
  apply arc_limit l (fun s => project F M (w s)) v
  simpa only [evaluate_project] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated
end
