module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control

/-! An excursion between the two lattice spheres, using only edges
inside the closed band. The old component label of the excursion
is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)


variable {A D : Finset Site} {ω : Sample} {i : Fin 2} {x y : Site} {s R : ℕ}

private theorem along {P : Site → Prop} (h : labels D ω i x = labels D ω i y)
    (step : ∀ e : LatticeBond, e ∈ internalBonds D → ω.2 i e = true →
      (P e.1 ↔ P (target e))) : P x ↔ P y := by
  rw [label_eq] at h
  induction h with
  | rel a b h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact step e.val e.property he
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

private theorem next {u v : Site} (hd : ‖v - u‖ = 1) :
    radius v ≤ radius u + 1 ∧ radius u ≤ radius v + 1 := by
  have hv : ‖v‖ ≤ ‖u‖ + 1 := by linarith only [norm_sub_norm_le v u, hd]
  have hu : ‖u‖ ≤ ‖v‖ + 1 := by
    linarith only [norm_sub_norm_le u v, norm_sub_rev v u, hd]
  rw [← cast_radius, ← cast_radius] at hv hu
  exact_mod_cast And.intro hv hu

/-- The excursion may come from a path which enters the band many times. -/
theorem excursion (hsR : s < R)
    (ha : ∀ z : Site, s ≤ radius z → radius z ≤ R → z ∈ A)
    (hx : ‖x‖ ≤ s) (hy : (R : ℝ) ≤ ‖y‖) (hxy : labels D ω i x = labels D ω i y) :
    ∃ u v : Site, ‖u‖ = s ∧ ‖v‖ = R ∧ labels A ω i u = labels A ω i v ∧
      labels D ω i u = labels D ω i x := by
  rw [← cast_radius] at hx hy
  have hx' : radius x ≤ s := by exact_mod_cast hx
  have hy' : R ≤ radius y := by exact_mod_cast hy
  by_contra bad
  let P (z : Site) := labels D ω i z = labels D ω i x ∧ radius z < R ∧
    (radius z < s ∨ ∃ u : Site, radius u = s ∧ labels A ω i u = labels A ω i z ∧
      labels D ω i u = labels D ω i x)
  have base : P x := by
    refine ⟨rfl, lt_of_le_of_lt hx' hsR, ?_⟩
    rcases hx'.lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨x, h, rfl, rfl⟩
  have step (u v : Site) (hd : ‖v - u‖ = 1)
      (h : labels D ω i u = labels D ω i v)
      (had : u ∈ A → v ∈ A → labels A ω i u = labels A ω i v)
      (hu : P u) : P v := by
    have hv := h.symm.trans hu.1
    have hu' := hu.2.1
    obtain ⟨h₁, h₂⟩ := next hd
    by_cases low : radius v < s
    · exact ⟨hv, by omega, .inl low⟩
    by_cases mid : radius v = s
    · exact ⟨hv, by omega, .inr ⟨v, mid, rfl, hv⟩⟩
    obtain ⟨w, hw, he, hw'⟩ := hu.2.2.resolve_left (by omega)
    have he' := he.trans (had (ha u (by omega) (by omega)) (ha v (by omega) (by omega)))
    refine ⟨hv, ?_, .inr ⟨w, hw, he', hw'⟩⟩
    by_contra hn
    have hR : radius v = R := by omega
    exact bad ⟨w, v, (cast_radius w).symm.trans (congrArg Nat.cast hw),
      (cast_radius v).symm.trans (congrArg Nat.cast hR), he', hw'⟩
  have stay (e : LatticeBond) (he : e ∈ internalBonds D) (ho : ω.2 i e = true) :
      P e.1 ↔ P (target e) := by
    have hd : ‖target e - e.1‖ = 1 := by
      rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]
    exact ⟨step _ _ hd (edge he ho) (fun hu hv => edge (mem_internal.mpr ⟨hu,hv⟩) ho),
      step _ _ ((norm_sub_rev _ _).trans hd) (edge he ho).symm
        (fun hv hu => (edge (mem_internal.mpr ⟨hu,hv⟩) ho).symm)⟩
  exact hy'.not_gt (((along (P := P) hxy stay).mp base).2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
