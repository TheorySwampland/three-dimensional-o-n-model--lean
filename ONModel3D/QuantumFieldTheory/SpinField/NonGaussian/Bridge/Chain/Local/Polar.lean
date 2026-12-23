module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Arms

/-! The mass of two arms as a double integral of the connected word, its polarisation in two separated marks, and the sign of the mixed term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology
theorem integral_three {μ : Measure (Point 2)} {f g h : Point 2 → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) : (Integrable (fun x => f x-g x-h x) μ) ∧
      ∫ x, (f x-g x-h x) ∂μ = (∫ x, f x ∂μ)-(∫ x, g x ∂μ)-∫ x, h x ∂μ := by
  have h₁ : Integrable (fun x => f x-g x) μ := hf.sub hg
  exact ⟨h₁.sub hh,by rw [integral_sub h₁ hh,integral_sub hf hg]⟩

theorem integral_four {μ : Measure (Point 2)} {f g h k : Point 2 → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) : ∫ x, (f x+g x)+(h x+k x) ∂μ =
      ((∫ x, f x ∂μ)+∫ x, g x ∂μ)+((∫ x, h x ∂μ)+∫ x, k x ∂μ) := by
  have h₁ : Integrable (fun x => f x+g x) μ := hf.add hg
  have h₂ : Integrable (fun x => h x+k x) μ := hh.add hk
  rw [integral_add h₁ h₂,integral_add hf hg,integral_add hh hk]

variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {a b ψ φ φ' : Point 2 → ℝ} {x y z X : Point 2} (W : World ν η U v)
include W

theorem bothMass_eq (hψ : Around r δ X ψ) (hb : Leg t b) (hδ : 0 < δ) (hr : r < t) :
    (∀ᵐ y, ψ y ≠ 0 → Integrable fun z => ψ z*bothValue ν U v b b X y z) ∧
      (Integrable fun y => ψ y*∫ z, ψ z*bothValue ν U v b b X y z) ∧
        bothMass ν U v ψ b X = ∫ y, ψ y*∫ z, ψ z*bothValue ν U v b b X y z := by
  obtain ⟨_,h₁,h₂⟩ := full_triple W hψ hb hδ hr (x := fun i => Harmonic.Spatial.index (v i) X)
    (Harmonic.Spatial.grid_limit W.joint.grows tendsto_const_nhds)
  have h₃ := (full_head W hψ hb hr).2
  have h₄ := ring_integrable W hψ hδ
  let R := ∫ y, ψ y*ringValue ν U v (y-X)
  let H := ∫ y, ψ y*legsValue ν U v b b y
  have e (y z : Point 2) : ψ z*bothValue ν U v b b X y z = ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z] -
      ringValue ν U v (y-X)*(ψ z*legsValue ν U v b b z)-ψ z*ringValue ν U v (z-X)*legsValue ν U v b b y := by
    rw [bothValue]; ring
  have hi : ∀ᵐ y, ψ y ≠ 0 → (Integrable fun z => ψ z*bothValue ν U v b b X y z) ∧
      ∫ z, ψ z*bothValue ν U v b b X y z = (∫ z, ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z])-
        ringValue ν U v (y-X)*H-R*legsValue ν U v b b y := h₂.mono fun y hy h₀ => by
    have k₁ := hy h₀
    have k₂ := h₃.const_mul (ringValue ν U v (y-X))
    have k₃ := h₄.mul_const (legsValue ν U v b b y)
    simp only [e]
    obtain ⟨j₁,j₂⟩ := integral_three k₁ k₂ k₃
    exact ⟨j₁,by rw [j₂,integral_const_mul,integral_mul_const]⟩
  have ha : (fun y => ψ y*∫ z, ψ z*bothValue ν U v b b X y z) =ᵐ[volume] fun y =>
      ψ y*(∫ z, ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z])-ψ y*ringValue ν U v (y-X)*H-
        R*(ψ y*legsValue ν U v b b y) := hi.mono fun y hy => by
    by_cases h₀ : ψ y = 0
    · simp only [h₀,zero_mul,mul_zero,sub_zero]
    · simp only [(hy h₀).2]; ring
  have k₂ := h₄.mul_const H
  have k₃ := h₃.const_mul R
  obtain ⟨j₁,j₂⟩ := integral_three h₁ k₂ k₃
  refine ⟨hi.mono fun y hy h₀ => (hy h₀).1,j₁.congr ha.symm,?_⟩
  rw [integral_congr_ae ha,j₂,integral_mul_const,integral_const_mul,bothMass]
  ring

theorem split_part (hφ : Around r δ X φ) (hφ' : Around r δ X φ') (ha : Leg t a) (hb : Leg t b) (hδ : 0 < δ) (hr : r < t)
    (hX : ‖X‖ < t) (hs : ∀ Y Z, φ Y ≠ 0 → φ' Z ≠ 0 → δ ≤ dist Y Z) :
    Integrable (fun p : Point 2 × Point 2 => φ p.1*(φ' p.2*bothValue ν U v a b X p.1 p.2)) (volume.prod volume) :=
  split_integrable hφ hφ' hδ hr hs (slice_continuous (continuous_both W ha hb) hX)

/-- Two separated marks. -/
theorem bothMass_polar (hφ : Around r δ X φ) (hφ' : Around r δ X φ') (hb : Leg t b) (hδ : 0 < δ) (hr : r < t)
    (hX : ‖X‖ < t) (hs : ∀ Y Z, φ Y ≠ 0 → φ' Z ≠ 0 → δ ≤ dist Y Z) :
    bothMass ν U v (φ+φ') b X = bothMass ν U v φ b X+bothMass ν U v φ' b X+2*splitMass ν U v φ φ' b b X := by
  obtain ⟨p₁,p₂,p₃⟩ := bothMass_eq W hφ hb hδ hr
  obtain ⟨q₁,q₂,q₃⟩ := bothMass_eq W hφ' hb hδ hr
  obtain ⟨_,_,s₃⟩ := bothMass_eq W (hφ.add hφ') hb hδ hr
  have m₁ := split_part W hφ hφ' hb hb hδ hr hX hs
  have m₂ := split_part W hφ' hφ hb hb hδ hr hX fun Y Z hY hZ => by rw [dist_comm]; exact hs Z Y hZ hY
  have g₁ : Integrable fun y => φ y*∫ z, φ' z*bothValue ν U v b b X y z :=
    m₁.integral_prod_left.congr (.of_forall fun y =>
      integral_const_mul (φ y) fun z => φ' z*bothValue ν U v b b X y z)
  have g₂ : Integrable fun y => φ' y*∫ z, φ z*bothValue ν U v b b X y z :=
    m₂.integral_prod_left.congr (.of_forall fun y =>
      integral_const_mul (φ' y) fun z => φ z*bothValue ν U v b b X y z)
  have h₁ : ∀ᵐ y, φ y ≠ 0 → Integrable fun z => φ' z*bothValue ν U v b b X y z := m₁.prod_right_ae.mono fun y hy h₀ =>
    (hy.const_mul (φ y)⁻¹).congr (.of_forall fun z => inv_mul_cancel_left₀ h₀ _)
  have h₂ : ∀ᵐ y, φ' y ≠ 0 → Integrable fun z => φ z*bothValue ν U v b b X y z := m₂.prod_right_ae.mono fun y hy h₀ =>
    (hy.const_mul (φ' y)⁻¹).congr (.of_forall fun z => inv_mul_cancel_left₀ h₀ _)
  have hae : (fun y => (φ+φ') y*∫ z, (φ+φ') z*bothValue ν U v b b X y z) =ᵐ[volume] fun y =>
      (φ y*(∫ z, φ z*bothValue ν U v b b X y z)+φ' y*∫ z, φ' z*bothValue ν U v b b X y z)+
        (φ y*(∫ z, φ' z*bothValue ν U v b b X y z)+φ' y*∫ z, φ z*bothValue ν U v b b X y z) := by
    filter_upwards [p₁,q₁,h₁,h₂] with y k₁ k₂ k₃ k₄
    have e (z : Point 2) : (φ+φ') z*bothValue ν U v b b X y z =
        φ z*bothValue ν U v b b X y z+φ' z*bothValue ν U v b b X y z := by rw [Pi.add_apply,add_mul]
    by_cases n₁ : φ y = 0
    · by_cases n₂ : φ' y = 0
      · simp only [Pi.add_apply,n₁,n₂,add_zero,zero_mul]
      · simp only [e]
        rw [integral_add (k₄ n₂) (k₂ n₂),Pi.add_apply,n₁]; ring
    · simp only [e]
      rw [integral_add (k₁ n₁) (k₃ n₁),Pi.add_apply]
      by_cases n₂ : φ' y = 0
      · rw [n₂]; ring
      · ring
  have hswap : ∫ y, φ' y*∫ z, φ z*bothValue ν U v b b X y z = splitMass ν U v φ φ' b b X := by
    calc _ = ∫ y, ∫ z, φ' y*(φ z*bothValue ν U v b b X y z) := by simp only [integral_const_mul]
      _ = ∫ z, ∫ y, φ' y*(φ z*bothValue ν U v b b X y z) := integral_integral_swap m₂
      _ = _ := by
        rw [splitMass]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only
        rw [both_flip b b X z y]
        ring
  rw [s₃,integral_congr_ae hae,integral_four p₂ q₂ g₁ g₂,hswap,← p₃,← q₃,splitMass]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
