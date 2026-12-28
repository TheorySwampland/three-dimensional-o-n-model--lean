module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Masking
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Physical

/-! Restricted products have the prescribed one-sided marginals.
For the normalized physical preparation it suffices to establish the
comparison separately on the plane together with either side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter
open StatisticalMechanics.Stiffness.Markov (lower upper)

variable {ι : Type*} {l : Filter ι} {A B E G J : ι → Set Site}
  {μ : ι → Measure Spin} {C : ι → Set Spin}

theorem join_sides
    (hd : ∀ᶠ i in l, Division (A i) (B i) (E i) (G i) (J i))
    (hc : ∀ᶠ i in l, Reads (A i ∩ B i) (C i))
    (hs : ∀ᶠ i in l, Side (A i) (B i) (E i) (μ i) ∧ Side (B i) (A i) (E i) (μ i))
    (ha : Mutual l (fun i => E i ∩ A i) μ
      (fun i => (replaced (G i) (J i)).restrict (C i)))
    (hb : Mutual l (fun i => E i ∩ B i) μ
      (fun i => (replaced (G i) (J i)).restrict (C i))) :
    Mutual l E μ (fun i => (both (A i) (B i) (G i) (J i)).restrict (C i)) := by
  refine Mutual.glue (ha.trans (Mutual.same ?_)) (hb.trans (Mutual.same ?_)) ?_
  · exact (hd.and hc).mono fun i hi _ hx he => (hi.1.one_restrict hi.2 hx he).symm
  · exact (hd.and hc).mono fun i hi _ hx he => (hi.1.other_restrict hi.2 hx he).symm
  filter_upwards [hd,hc,hs] with i hi hi' hu
  obtain ⟨h₁,h₂⟩ := hi.both_sides hi'
  exact ⟨hi.plane,fun x _ => hi.cover x,hu.1,h₁,hu.2,h₂⟩

theorem join_physical {a : ι → Fin 3} {c : ι → ℤ} {p : ι → Pair}
    (hd : ∀ᶠ i in l, Division (lower (a i) (c i)) (upper (a i) (c i)) (E i) (G i) (J i))
    (hc : ∀ᶠ i in l, Reads (lower (a i) (c i) ∩ upper (a i) (c i)) (C i))
    (hp : ∀ᶠ i in l, fieldMeasure (p i) ≠ 0 ∧
      Placed (lower (a i) (c i)) (upper (a i) (c i)) (fieldMeasure (p i)).toMeasure)
    (ha : Mutual l (fun i => E i ∩ lower (a i) (c i))
      (fun i => (normalizedLaw (fieldMeasure (p i))).toMeasure)
      (fun i => (replaced (G i) (J i)).restrict (C i)))
    (hb : Mutual l (fun i => E i ∩ upper (a i) (c i))
      (fun i => (normalizedLaw (fieldMeasure (p i))).toMeasure)
      (fun i => (replaced (G i) (J i)).restrict (C i))) :
    Mutual l E (fun i => (normalizedLaw (fieldMeasure (p i))).toMeasure)
      (fun i => (both (lower (a i) (c i)) (upper (a i) (c i)) (G i) (J i)).restrict (C i)) :=
  join_sides hd hc (hp.mono fun i h => physical_sides (E i) h.1 h.2) ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
