module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Basis

/-! The magnetic inputs on the doubly selected lattice sequence.
All fields, walls and observations below use the same rows. The
limiting radial vector is allowed to occupy the entire finite band. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter Critical.Interaction
open scoped Topology

/-- Tests at radii one and two, the finite-band coordinates at smaller
dyadic radii, and reconstruction of the whole-lattice exterior signs. -/
def Magnetic (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole) (r S z : ℕ → ℝ)
    (Δ e α : ℝ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (B : Band V e α) (w : ℕ → V),
      Coordinates L G H r S z B w ∧ Exterior L G H r S z Δ (w 0) ∧
      Tendsto (measured L G H A r S z 1) atTop (𝓝 (B.test (w 0))) ∧
      Tendsto (measured L G H A r S z 2) atTop (𝓝 (B.test (B.dilate (w 0))))

/-- A sufficiently fine mesh can retain auxiliary magnetic tests on
each row. Only the physical scale, its limiting law and the allowed
growth on smaller walls enter this condition. -/
def Reconstruction (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ) (E : FieldLaw 2 → ℝ)
    (H A : Dipole) (α : ℝ) : Prop :=
  ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ →
    ∀ r S z : ℕ → ℝ, Tendsto S atTop atTop → HasFieldLimit atTop (zoom P G ∘ S) Q →
    (∀ i, 1 ≤ r i) → Tendsto (fun i => r i / S i) atTop (𝓝 0) → (∀ i, 0 < z i) →
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ n in atTop, good i n) ∧
    ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Tendsto v atTop atTop →
      (∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^(E Q+α) < b →
        ∀ᶠ i in atTop, back (L ∘ v) G H r S z j i < b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Exchange Δ (doubled (L ∘ v) G H r S z ∘ φ)
          (fun j => back (L ∘ v) G H r S z j ∘ φ) (fun j => full (L ∘ v) G H r S z j ∘ φ) ∧
        Magnetic (L ∘ v ∘ φ) G H A (r ∘ φ) (S ∘ φ) (z ∘ φ) Δ (E Q) α

variable {L : ℕ → Row} {P : FieldLaw 2} {G d : ℝ → ℝ} {E : FieldLaw 2 → ℝ}
  {H A : Dipole} {α Δ e C : ℝ} {r S z : ℕ → ℝ}

/-- The norm growth and the implication for a zero vector both
follow from the bounded records with their actual lattice wall costs. -/
theorem Magnetic.vector (h : Magnetic L G H A r S z Δ e α)
    (hc : BoundedTests L G H C) (hC : 0 < C) (hgap : e+α < 4*Δ)
    (hS : Tendsto S atTop atTop) (hr : ∀ i, 1 ≤ r i)
    (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0)) (hz : ∀ i, 0 < z i)
    (hb : ∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^(e+α) < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) :
    RadialVector e α (measured L G H A r S z 1) (measured L G H A r S z 2)
      (full L G H r S z) := by
  obtain ⟨V, hV, hV', B, w, hw, he, hu, hv⟩ := h
  exact ⟨V, hV, hV', B, w 0, hw.reachable hc hC hS hr hs hz hb, hu, hv,
    fun hx => he.vanish hx hS hz hgap hb⟩

/-- Transfer the magnetic estimates to any moving energy function
with the prescribed limits. Its values at finite scales need never
enter the reconstruction. -/
theorem Reconstruction.recovery (h : Reconstruction L P G E H A α)
    (hc : BoundedTests L G H C) (hC : 0 < C)
    (hgap : ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ → E Q + α < 4*Δ)
    (he : ∀ (s : ℕ → ℝ) (Y : FieldLaw 2) (Δ e : ℝ),
      Limit P G d s Y Δ e → Scales Y Δ ∧ e = E Y) :
    Recovery L P G d H A α := by
  intro r S z Q Δ e hl hr hs hz
  obtain ⟨hΔ, rfl⟩ := he S Q Δ e hl
  have hQ : Q ∈ cluster P G := ⟨S, hl.large, hl.field.1⟩
  obtain ⟨good, hg, ht⟩ := h Q hQ Δ hΔ r S z hl.large hl.field hr hs hz
  refine ⟨good, hg, fun v hv hvt hb => ?_⟩
  obtain ⟨φ, hφ, he', hm⟩ := ht v hv hvt hb
  have hp := hφ.tendsto_atTop
  exact ⟨φ, hφ, he', hm.vector (hc.subseq (hvt.comp hp)) hC (hgap _ hQ Δ hΔ)
    (hl.large.comp hp) (fun i => hr (φ i)) (hs.comp hp) (fun i => hz (φ i))
    fun j b hj => hp.eventually (hb j b hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
