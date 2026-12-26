module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Frame.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Lift

/-! Pass the three insertion estimates to the free pair of samples.
The quadratic observable uses the finite bare edge in each volume,
so the coefficient of its direct pairing is preserved in the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : State} {v : Dose} {a b : Site → ℝ} {r B : ℝ} {S : Site → Site → Prop}
    {P N : Legs} {A : Set Site} {i j k : Site}

private theorem contains (i : Site) : ∀ᶠ Λ : Finset Site in atTop, i ∈ Λ := by
  filter_upwards [eventually_ge_atTop ({i} : Finset Site)] with Λ h
  exact h (Finset.mem_singleton_self i)

private theorem insert_limit (hν : IsFreeBoundaryState betaChi ν) (v : Dose) (P N : Legs)
    {F : Sample Site → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => insert (XY.freeLaw betaChi Λ) v P N F) atTop (𝓝 (insert ν v P N F)) :=
  tendsto_mean hν (((continuous_word continuous_spin P N).mul (continuous_tilt v)).mul hF)

private theorem fee_limit (hν : IsFreeBoundaryState betaChi ν)
    (v : Dose) (a b : Site → ℝ) (P N : Legs) :
    Tendsto (fun Λ => Replica.mass (graph Λ) (field Λ v) * Probe.fee (P.length + N.length) *
      Probe.load a b P N) atTop (𝓝 (mass ν v * Probe.fee (P.length + N.length) *
        Probe.load a b P N)) :=
  ((tendsto_mass hν v).mul_const _).mul_const _

theorem Frame.single_le (h : Frame ν v a b r S P N A)
    (hν : IsFreeBoundaryState betaChi ν) (hi : i ∈ A) :
    |insert ν v P N (Probe.single i)| ≤
      mass ν v * Probe.fee (P.length + N.length) * Probe.load a b P N * r ^ 2 := by
  refine le_of_tendsto_of_tendsto (insert_limit hν v P N (Probe.continuous_single i)).abs
    ((fee_limit hν v a b P N).mul_const (r ^ 2)) ?_
  filter_upwards [eventually_ge_atTop v.support, inside_eventually P, inside_eventually N,
    contains i] with Λ hv hp hn hi'
  have H := (h.restrict hν Λ).single_le (i := ⟨i, hi'⟩) hi
  rw [← finite_insert_single hv hp hn, hp.trim_length, hn.trim_length, load_trim a b hp hn] at H
  exact H

theorem Frame.triple_le (h : Frame ν v a b r S P N A)
    (hν : IsFreeBoundaryState betaChi ν) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hB : 0 ≤ B)
    (hij : edge ν i j ≤ B) (hik : edge ν i k ≤ B) (hjk : edge ν j k ≤ B) :
    insert ν v P N (triple i j k) ≤ mass ν v * Probe.fee (P.length + N.length) *
      Probe.load a b P N * (B + r ^ 2) ^ 3 := by
  refine le_of_tendsto_of_tendsto (insert_limit hν v P N (continuous_triple i j k))
    ((fee_limit hν v a b P N).mul_const ((B + r ^ 2) ^ 3)) ?_
  filter_upwards [eventually_ge_atTop v.support, inside_eventually P, inside_eventually N,
    contains i, contains j, contains k] with Λ hv hp hn hi' hj' hk'
  have H := (h.restrict hν Λ).triple_le (i := ⟨i, hi'⟩) (j := ⟨j, hj'⟩) (k := ⟨k, hk'⟩)
    hi hj hk hB ((response_le_edge hν _ _).trans hij) ((response_le_edge hν _ _).trans hik)
    ((response_le_edge hν _ _).trans hjk)
  rw [← finite_insert_triple hv hp hn, hp.trim_length, hn.trim_length, load_trim a b hp hn] at H
  exact H

theorem Frame.pair_le (h : Frame ν v a b r S P N A)
    (hν : IsFreeBoundaryState betaChi ν) (hi : i ∈ A) (hj : j ∈ A) :
    insert ν v P N (Response.physicalPair (edge ν i j) i j) ≤
      mass ν v * Probe.fee (P.length + N.length) * Probe.load a b P N *
        (edge ν i j + r ^ 2) * r ^ 2 := by
  have he := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_edge hν) i) j
  refine le_of_tendsto_of_tendsto
    (tendsto_insert_param hν v P N (F := fun G : ℝ => Response.physicalPair G i j)
      (continuous_physicalPair_param i j) he)
    (((fee_limit hν v a b P N).mul (he.add_const (r ^ 2))).mul_const (r ^ 2)) ?_
  filter_upwards [eventually_ge_atTop v.support, inside_eventually P, inside_eventually N,
    contains i, contains j] with Λ hv hp hn hi' hj'
  have H := (h.restrict hν Λ).pair_le h.hr (i := ⟨i, hi'⟩) (j := ⟨j, hj'⟩) hi hj
  rw [← finite_insert_pair hv hp hn, hp.trim_length, hn.trim_length, load_trim a b hp hn] at H
  rw [Bridge.freeResponse, dite_eq_left ⟨hi', hj'⟩]
  exact H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
