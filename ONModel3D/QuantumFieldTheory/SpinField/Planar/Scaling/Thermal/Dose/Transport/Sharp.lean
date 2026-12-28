module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Profile

/-! The finite-order prediction estimate with its channel-dependent
root factor. The order cutoff and the lower multiple of the diameter
can be changed independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (wick_congr)

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K L k l m : ℕ} {a H C : ℝ} {x : I → LatticeBond} {A : Finset I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2}

def Sharp (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K k : ℕ) (a H : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → LatticeBond)
    (q : I → Prop) [DecidablePred q] (flag : Bool) (j : Fin 2) (A : Finset I),
    A.card ≤ K → ∀ z ∈ A, ∀ m : ℕ, k ≤ m →
      (∀ i ∈ A, ∀ u ∈ A, (k : ℝ) * gap (x i) (x u) ≤ m) →
        ∃ t : Cumulant.Tree I, t.Fits A ∧
          prediction (body ν T M R K x q flag j A z) m ≤
            H * t.product R a x A * price ν R m (legs q flag A)

omit [DecidableEq I] [DecidableEq J] in
theorem legs_map (q : I → Prop) [DecidablePred q] (flag : Bool)
    (e : J ↪ I) (A : Finset J) :
    legs q flag (A.map e) = legs (fun i => q (e i)) flag A := by
  rw [legs,sum_map]
  rfl

theorem body_map (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (flag : Bool) (j : Fin 2) (e : J ↪ I) (A : Finset J) (z : J) :
    body ν T M R K x q flag j (A.map e) (e z) =
      body ν T M R K (x ∘ e) (fun i => q (e i)) flag j A z := by
  unfold body
  refine congrArg (observe (x (e z)).1) ?_
  funext σ
  rw [cluster,filter_map,corrected_map,prod_map]
  rfl

theorem cluster_cut (hK : A.card ≤ K) (hL : A.card ≤ L) :
    cluster ν T M R K x q flag j A = cluster ν T M R L x q flag j A := by
  funext σ
  rw [cluster,cluster,corrected,corrected]
  refine congrArg (· * _) (wick_congr _ fun S hs _ => ?_)
  have h := card_le_card (hs.trans (filter_subset _ _))
  rw [truncate,truncate]
  exact (ite_eq_left (h.trans hK)).trans (ite_eq_left (h.trans hL)).symm

theorem Sharp.local (h : Sharp ν T M R K k a H) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < R) (ha : 0 ≤ a) (hk : 0 < k) (hh : 0 ≤ H) (hc : Control ν a C) :
    Local ν T M R K k a (H*C) := by
  intro n x flag j A hA z hz m hm hd
  obtain ⟨t,ht,hp⟩ := h x heat flag j A hA z hz _ hm hd
  refine ⟨t,ht,hp.trans ?_⟩
  have h' := hc.bound hν ha hr (hk.trans_le hm) (legs heat flag A)
  refine (mul_le_mul_of_nonneg_left h'
    (mul_nonneg hh (show 0 ≤ t.product R a x A from (Real.exp_pos _).le))).trans_eq ?_
  ring

theorem Sharp.enlarge (h : Sharp ν T M R K k a H) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < R) (hk : 0 < k) (hl : k ≤ l) (hc : H ≤ C) :
    Sharp ν T M R K l a C := by
  intro I _ _ x q _ flag j A hA z hz m hm hd
  obtain ⟨t,ht,hp⟩ := h x q flag j A hA z hz _ (hl.trans hm)
    (fun i hi u hu => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
      (gap_pos (x i) (x u)).le).trans (hd _ hi _ hu))
  exact ⟨t,ht,hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    (price_pos hν hr (hk.trans_le (hl.trans hm)) _).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
