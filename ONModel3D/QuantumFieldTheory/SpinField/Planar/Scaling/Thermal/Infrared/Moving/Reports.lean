module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Report
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Predict

/-! Select a single prediction in each sufficiently fine row. Rows preceding that choice have all coefficients zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

private theorem choose_coeff {N : ℕ} (Y : ℕ → Fin N → Observable)
    (hy : ∀ i m σ, |Y i m σ| ≤ 1) (P : ℕ → Observable → Prop)
    (hp : ∀ᶠ i in atTop, ∃ m, P i (Y i m)) :
    ∃ a : ℕ → Fin N → ℝ, (∀ i m, |a i m| ≤ 1) ∧
      (∀ i σ, |(∑ m, a i m • Y i m : Observable) σ| ≤ 1) ∧
      ∀ᶠ i in atTop, P i (∑ m, a i m • Y i m) := by
  have pick (i : ℕ) : ∃ v : Fin N → ℝ, (∀ m, |v m| ≤ 1) ∧
      (∀ σ, |(∑ m, v m • Y i m : Observable) σ| ≤ 1) ∧
      ((∃ m, P i (Y i m)) → P i (∑ m, v m • Y i m)) := by
    by_cases h : ∃ m, P i (Y i m)
    · obtain ⟨k,hk⟩ := h
      refine ⟨fun m => if m = k then 1 else 0, ?_, ?_, ?_⟩
      · intro m
        by_cases he : m = k <;> simp [he]
      · simp [ite_smul, hy]
      · simp [ite_smul, hk]
    exact ⟨fun _ => 0, by simp, by simp, fun hm => (h hm).elim⟩
  choose a ha hb he using pick
  exact ⟨a, ha, hb, hp.mono he⟩

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
    {Δ p C M K : ℝ} {n : ℕ}

theorem reports (hS : IsRawField S) (h : Aligned L b a u) (hm : Menu S b a z Δ)
    (ht : Expansion.Trial L G H r u w Δ p C M K n) :
    Expansion.Reports L G H r u w (fun j i => ⇑(pulse hS Δ a z j i))
      (form hS Δ a z L G H r w) := by
  refine ⟨fun j A => Eventually.of_forall fun i => pairing_pulse hS h Δ G H r w j i A, ?_⟩
  intro j δ hd T hT ε he
  obtain ⟨R,hw⟩ := h.walls ht j T hd
  obtain ⟨N,X,hp⟩ := hm j R (ε/T) (div_pos he hT)
  let A (m : Fin N) : Test := Finsupp.single ((X m).weaken annulus_outer) 1
  let Y (i : ℕ) (m : Fin N) := pulse hS Δ a z j i (A m)
  have atom (i m) : Y i m = sample hS (scaledMesh (beat j) (a i))
      (scaledUnit Δ (beat j) (z i)) (X m).row := by
    unfold Y pulse A
    rw [observe_atom, one_smul]
    rfl
  let P (i : ℕ) (V : Observable) : Prop :=
    |Infrared.pairing (L i).state (clipped T (layer L G H r u w j 1 i))
        (score (layer L G H r u w j 64 i) hd) -
      Infrared.pairing (L i).state (clipped T (layer L G H r u w j 1 i)) V| ≤ ε
  refine ⟨N,A,choose_coeff Y (fun i m σ => ?_) P ?_⟩
  · rw [atom]
    exact (X m).apply_bound _
  filter_upwards [hw,hp] with i hw' hp'
  obtain ⟨hX,hZ⟩ := hw'
  have hu : Panel.Predicts (L i).state (fun m σ => Y i m σ)
      (Panel.inner (scaledMesh (beat j) ∘ a) i)
      (Panel.outer (scaledMesh (beat j) ∘ a) R i) (ε/T) := by
    simp_rw [atom,h.state]
    exact hp'.1
  obtain ⟨m,hm⟩ := predict hu zero_lt_one hT (score_bound _ hd) (clip_bound hT _) hZ hX
  rw [one_mul, one_mul, mul_div_cancel₀ _ hT.ne', symmetric, symmetric _ (Y i m)] at hm
  exact ⟨m,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
