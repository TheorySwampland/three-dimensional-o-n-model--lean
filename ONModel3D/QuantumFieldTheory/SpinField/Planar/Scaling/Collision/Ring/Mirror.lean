module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Across
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Cauchy

/-! Reflection across a plane separating one cluster from all remaining
shells. The outside cost is uniform in the mesh. It is used only while
the remaining geometry is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian Replica
open Free (Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
  {Γ : Gauge} {Δ C M T η δ : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {w : Wall}

structure Paired (Δ C M T η : ℝ) (r : K → ℝ)
    (D : K → Zone) (t : K → ℝ) : Prop extends Plan Δ C M T η r D t where
  small_pair : ∀ j, cost M t j ≤ 1/16
  tiny_pair : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4

structure PairedAt (Γ : Gauge) (C M T η : ℝ) (r : K → ℝ)
    (D : K → Zone) (t : K → ℝ) : Prop extends PlanAt Γ C M T η r D t where
  small_pair : ∀ j, cost M t j ≤ 1/16
  tiny_pair : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4

theorem Paired.general (hp : Paired Δ C M T η r D t) :
    PairedAt (homogeneous Δ) C M T η r D t :=
  ⟨hp.toPlan.general,hp.small_pair,hp.tiny_pair⟩

theorem PairedAt.original (hp : PairedAt (homogeneous Δ) C M T η r D t) :
    Paired Δ C M T η r D t :=
  ⟨hp.toPlanAt.original,hp.small_pair,hp.tiny_pair⟩

theorem PairedAt.exterior_le (hp : PairedAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      |exterior ν z n w.axis (w.height n) (fields D z n t) s P N| ≤
        exteriorCostAt T Γ δ (P.length + N.length) := by
  filter_upwards [hp.ordered h hc,hp.across h hw,hp.twin_access h hw hδ]
    with n ho ha he P N hn s
  exact Ring.exterior_le_at ho.1 h.free ha ho.2 hp.small_pair hp.tiny_pair (he hn) s

theorem PairedAt.cauchy (hp : PairedAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      ∀ {J : Type} (a : Finset J) (c : J → ℝ) (U V : J → Legs),
      (∀ j ∈ a, inside (side w.axis (w.height n) (!w.above)) (U j) (V j)) →
      (∑ j ∈ a, c j * scaled ν z n (fields D z n t) s (U j ++ P) (V j ++ N)) ^ 2 ≤
        (∑ j ∈ a, ∑ l ∈ a, c j * c l *
          gram ν z n w.axis (w.height n) (U j) (V j) (U l) (V l)) *
            exteriorCostAt T Γ δ (P.length + N.length) := by
  have hu := (Harmonic.Spatial.unit_zero tendsto_id).eventually (ge_mem_nhds hδ)
  filter_upwards [hp.exterior_le h hc hw hδ,(hp.support_side z hw).filter_mono Γ.late,
    hu.filter_mono Γ.late]
    with n he hf hn P N hP s J a c U V hi
  exact (Ring.cauchy h.free z n (hP.inside hn) (hf s) a c U V hi).trans
    (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (he hP s))
      (gram_sum_nonneg h.free z n a c U V hi))

theorem Paired.exterior_le (hp : Paired Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      |exterior ν z n w.axis (w.height n) (fields D z n t) s P N| ≤
        exteriorCost T Δ δ (P.length + N.length) :=
  hp.general.exterior_le (h.control hg) hc.general hw hδ

theorem Paired.cauchy (hp : Paired Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      ∀ {J : Type} (a : Finset J) (c : J → ℝ) (U V : J → Legs),
      (∀ j ∈ a, inside (side w.axis (w.height n) (!w.above)) (U j) (V j)) →
      (∑ j ∈ a, c j * scaled ν z n (fields D z n t) s (U j ++ P) (V j ++ N)) ^ 2 ≤
        (∑ j ∈ a, ∑ l ∈ a, c j * c l *
          gram ν z n w.axis (w.height n) (U j) (V j) (U l) (V l)) *
            exteriorCost T Δ δ (P.length + N.length) :=
  hp.general.cauchy (h.control hg) hc.general hw hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
