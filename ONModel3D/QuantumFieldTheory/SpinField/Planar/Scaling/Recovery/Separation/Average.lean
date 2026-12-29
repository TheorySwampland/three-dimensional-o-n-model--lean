module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Scale

/-! # Choosing a union of cubes with small conditional covariance -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Current.Lattice.Layer (load load_loaded Loaded mesh mesh_pos size size_nonneg
  variance_form)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Chain (variance)
open NonGaussian.Threshold (betaChi_pos)

variable {f k : SpinTest 2} {B R : ℝ} {b : Spacing}

open StatisticalMechanics PhaseDiagram
open Threshold (axial axial_nonneg)
open Current.Lattice.Layer (cost crossing crossing_nonneg expField size_total pigeon response_sum)
open NonGaussian.Bridge.Prediction (observedSites)
open Cell (information)

variable {N m M : ℕ} {C t ε : ℝ} {Y : Shift N → Finset Site}

/-- The scale-dependent part of the estimate is confined to the last term. -/
theorem average (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasCompactSupport ⇑f) (hk : HasCompactSupport ⇑k)
    (hb : b.val ≤ 1) (hB : 0 < B) (hm : 2*R ≤ m) (hM : 2*m ≤ M)
    (hp : ∀ c, Loaded z b B R fun x => load z b f x c)
    (hq : ∀ c, Loaded z b B R fun x => load z b k x c)
    (hv : ∀ Λ : Finset Site, variance (freeGraph betaChi_pos.le Λ)
      (size (fun x : ↥Λ => load z b f x.val) + size (fun x : ↥Λ => load z b k x.val)) 1 ≤ C)
    (hh : Hit Y (M * meshRadius b) (load z b f) (load z b k))
    (hu : ∀ s, ∀ x ∈ Y s, load z b f x = 0) (hw : ∀ s, ∀ x ∈ Y s, load z b k x = 0)
    (ht : 0 < t) :
    let L := 4 * Real.exp (5184*C)
    let A := 2 * B * (2 * |R| + 1)^3
    ∃ s, error ν.toMeasure (information (Y s : Set Site)) (expField hS z b f hf)
        (expField hS z b k hk) ≤
      t * L + 1/t * L * ((999/1000:ℝ)^N * C +
        12 * A^2 * ((z b).val^2 * axial ν (M * meshRadius b))) := by
  intro L A
  let r := m * meshRadius b
  have h₁ (x c) (hx : load z b f x c ≠ 0) : x ∈ box r := loaded_box (hp c) hm hx
  have h₂ (x c) (hx : load z b k x c ≠ 0) : x ∈ box r := loaded_box (hq c) hm hx
  have h₃ : 2*r ≤ M * meshRadius b := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hM
  let D := (999/1000:ℝ)^N * C + 12 * A^2 * ((z b).val^2 * axial ν (M * meshRadius b))
  let H (Λ : Finset Site) (s : Shift N) := error (XY.freeLaw betaChi Λ).toMeasure
    (information (Y s : Set Site)) (expField hS z b f hf) (expField hS z b k hk)
  have he : ∀ᶠ Λ in atTop, ∃ s, H Λ s ≤ t * L + 1/t * L * D := by
    filter_upwards [choice hν h₃ hh h₁ h₂,eventually_ge_atTop (box r)] with Λ hΛ hbox
    obtain ⟨s,hs⟩ := hΛ
    let g := freeGraph betaChi_pos.le Λ
    let p := fun x : ↥Λ => load z b f x.val
    let q := fun x : ↥Λ => load z b k x.val
    have hc : cost g p q ≤ L :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hv Λ) (by norm_num))) (by norm_num)
    have h₀ : 0 ≤ cost g p q := by unfold cost; positivity
    have hl : 0 ≤ L := h₀.trans hc
    have hx : crossing g (observedSites Λ (Y s)) p q ≤ D := by
      refine hs.trans (add_le_add (mul_le_mul_of_nonneg_left
        ((response_sum g p q).trans (hv Λ)) (by positivity)) ?_)
      have hz := axial_nonneg hν (M * meshRadius b)
      have hP : 0 ≤ ∑ x, size p x := Finset.sum_nonneg fun x _ => size_nonneg p x
      have hQ : 0 ≤ ∑ x, size q x := Finset.sum_nonneg fun x _ => size_nonneg q x
      have hp' : (∑ x, size p x) ≤ A * (z b).val := size_total hb hB.le Λ hp
      have hq' : (∑ x, size q x) ≤ A * (z b).val := size_total hb hB.le Λ hq
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hp' hq' hQ (hP.trans hp'))
        (mul_nonneg (by norm_num) hz)).trans_eq (by ring)
    refine ⟨s,(region hS hf hk (Λ := Λ) (fun x c h => hbox (h₁ x c h))
      (fun x c h => hbox (h₂ x c h)) (hu s) (hw s) ht).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left hc ht.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hx (crossing_nonneg ..)
        (mul_nonneg (by positivity) hl))
  obtain ⟨s,hs⟩ := pigeon he
  exact ⟨s,le_of_tendsto_of_frequently (tendsto_region hν (Y s) _ _) hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
