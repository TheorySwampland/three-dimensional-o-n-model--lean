module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Representative
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! Factor the stationary set into finitely many formal branches.
Descent of the ideals and descent of scalar functions are separated
so that the two distinct requirements on each branch remain visible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open Selection.Terminal Selection.Valuation
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι κ : Type} [Fintype ι] [Finite κ]

abbrev stationaryIdeal (F : ι → MvPowerSeries ι ℂ) := Ideal.span (Set.range F)

def Extended (P : Ideal (MvPowerSeries ι ℂ)) : Prop :=
  (P.comap (inclusion ι)).map (inclusion ι) = P

theorem Extended.intersection {P : κ → Ideal (MvPowerSeries ι ℂ)}
    (he : ∀ i, Extended (P i)) : Extended (⨅ i, P i) := by
  have hp : (⨅ i, P i).comap (inclusion ι) = ⨅ i, (P i).comap (inclusion ι) := by
    ext p
    simp only [Ideal.mem_comap,Ideal.mem_iInf]
  rw [Extended,hp,map_intersection]
  exact iInf_congr fun i => he i

variable {F : ι → MvPowerSeries ι ℂ}

theorem of_minimal (he : ∀ P ∈ (stationaryIdeal F).minimalPrimes, Extended P) :
    Extended (stationaryIdeal F).radical := by
  let S := (stationaryIdeal F).minimalPrimes
  have : Finite S := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).to_subtype
  have hi : (⨅ P : S, P.val) = (stationaryIdeal F).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    ext x
    rw [Ideal.mem_iInf,Ideal.mem_sInf]
    exact ⟨fun h P hp => h ⟨P,hp⟩,fun h P => h P.property⟩
  rw [← hi]
  exact Extended.intersection fun i => he i i.property

omit [Fintype ι] in
theorem stationary_iff (a : Arc ι) :
    (∀ i, a (F i) = 0) ↔ (stationaryIdeal F).radical ≤ RingHom.ker a := by
  constructor
  · intro h
    have hi : stationaryIdeal F ≤ RingHom.ker a := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i
    exact (Ideal.radical_mono hi).trans_eq (RingHom.ker_isPrime a).radical
  exact fun h i => h (Ideal.le_radical (Ideal.subset_span (Set.mem_range_self i)))

omit [Fintype ι] in
theorem Extended.reduced (he : Extended (stationaryIdeal F).radical) :
    Reduced F ((stationaryIdeal F).radical.comap (inclusion ι) : Set (convergent ι)) := by
  intro a _
  rw [stationary_iff]
  constructor
  · exact fun h p hp => h hp
  intro h
  rw [← he]
  exact Ideal.map_le_iff_le_comap.mpr (fun p hp => h p hp)

theorem arc_ext {x y : MvPowerSeries ι ℂ}
    (h : ∀ a : Arc ι, IsLocalHom a → a x = a y) : x = y := by
  let o : MvPowerSeries ι ℂ →ₐ[ℂ] ℂ :=
    { MvPowerSeries.constantCoeff with commutes' := fun c => MvPowerSeries.constantCoeff_C c }
  have : IsDomain (MvPowerSeries ι ℂ) := NoZeroDivisors.to_isDomain _
  by_contra hn
  have hx : x-y ∉ (⊥ : Ideal (MvPowerSeries ι ℂ)) :=
    fun hh => hn (sub_eq_zero.mp (Ideal.mem_bot.mp hh))
  obtain ⟨a,ha,_,hne⟩ := Probe.curve_through o bot_le hx
  have hl : IsLocalHom a := by
    constructor
    intro p hp
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hc := hp.map PowerSeries.constantCoeff
    rw [ha] at hc
    exact hc
  exact hne (by rw [map_sub,h a hl,sub_self])

variable {β : Type} [Fintype β] {f : Arc ι → Series}

omit [Fintype ι] in
theorem pullback (A : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries β ℂ)
    (ha : IsLocalHom A) (hf : ∀ i, A (F i) = 0)
    {x : MvPowerSeries ι ℂ} (hx : ∀ a : Stationary F, a.val x = f a.val)
    {u : MvPowerSeries β ℂ} (hu : ∀ b : Arc β, IsLocalHom b → f (b.comp A) = b u) :
    A x = u := by
  apply arc_ext
  intro b hb
  let a : Stationary F := ⟨b.comp A,⟨fun p hp => isUnit_of_map_unit A p
    (isUnit_of_map_unit b _ hp)⟩,fun i => by rw [AlgHom.comp_apply,hf,map_zero]⟩
  exact (hx a).trans (hu b hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
