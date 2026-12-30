module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vanish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Derive

/-! The current of a heated field for the translation in time. The local
operators are the smooth elements of an increasing family of algebras, and
each cut-off field commutes with the smooth elements of an outer algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter UniqueCFT.Geometry.Wedge
open scoped ContDiff InnerProductSpace

variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H} {Ω : H}

theorem fixed_orbit (h : ∀ t, U t Ω = Ω) : Ω ∈ orbit U := by
  rw [mem_orbit,funext h]
  exact contDiff_const

variable [CompleteSpace H]

/-- A heated field with a cut-off for each region. -/
structure Localized (Ω : H) (Φ : Heated U heat J) (hc : Clock U heat)
    (inner outer : I → VonNeumannAlgebra H) (cut : I → J) : Prop where
  group : Group U
  fixed : ∀ t, U t Ω = Ω
  directed : Directed (· ≤ ·) inner
  apart : ∀ i, inner i ≤ (outer i).commutant
  dense : Dense {v | ∃ i, ∃ X ∈ smooth U (inner i), X Ω = v}
  outer_dense : ∀ i, Dense ((fun Y : H →L[ℂ] H => Y Ω) '' (smooth U (outer i) : Set (H →L[ℂ] H)))
  real : ∀ i a, 0 < a → ∀ v w, ⟪v,Φ.op (cut i) a a w⟫_ℂ = ⟪Φ.op (cut i) a a v,w⟫_ℂ
  commute : ∀ i Y (hY : Y ∈ smooth U (outer i)) (v : orbit U),
    Φ.field hc (cut i) ⟨Y v,smooth_orbit hY v.property⟩ = Y (Φ.field hc (cut i) v)
  same : ∀ {i j X} (hi : X ∈ smooth U (inner i)) (_ : X ∈ smooth U (inner j)),
    Φ.field hc (cut i) ⟨X Ω,smooth_orbit hi (fixed_orbit fixed)⟩ -
        X (Φ.field hc (cut i) ⟨Ω,fixed_orbit fixed⟩) =
      Φ.field hc (cut j) ⟨X Ω,smooth_orbit hi (fixed_orbit fixed)⟩ -
        X (Φ.field hc (cut j) ⟨Ω,fixed_orbit fixed⟩)

/-- The current of a localized field. -/
def Localized.current {Φ : Heated U heat J} {hc : Clock U heat}
    {inner outer : I → VonNeumannAlgebra H} {cut : I → J}
    (h : Localized Ω Φ hc inner outer cut) : Current Ω I where
  ops i := smooth U (inner i)
  directed i j := by
    obtain ⟨k,h₁,h₂⟩ := h.directed i j
    exact ⟨k,smooth_mono h₁,smooth_mono h₂⟩
  domain := orbit U
  vacuum := fixed_orbit h.fixed
  stable hX v hv := smooth_orbit hX hv
  field i := Φ.field hc (cut i)
  symmetric i := Φ.field_symmetric hc (cut i) (h.real i)
  der := derive U
  der_mem hX := h.group.derive_mem hX
  der_add hX hY := derive_add hX hY
  der_smul hX c := derive_smul hX c
  der_mul hX hY := h.group.derive_mul hX hY
  der_star hX := derive_star hX
  der_mean hX := derive_mean hX h.fixed
  same hi hj := h.same hi hj
  outside i := smooth U (outer i)
  outside_dense := h.outer_dense
  outside_stable hY v hv := smooth_orbit hY hv
  outside_commute {i X Y} hX hY :=
    (VonNeumannAlgebra.mem_commutant_iff.mp
      (h.apart i (h.group.mem_of_smooth hX)) Y (h.group.mem_of_smooth hY)).symm
  outside_field hY v := h.commute _ _ hY v
  dense := h.dense

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
