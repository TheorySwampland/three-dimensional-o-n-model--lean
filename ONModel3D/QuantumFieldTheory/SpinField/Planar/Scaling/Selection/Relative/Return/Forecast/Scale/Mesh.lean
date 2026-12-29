module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Bin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction
import Mathlib.Tactic.Ring

/-! The discrete bin depends only on the negative sites of the
same macroscopic box, with a polynomial price in the layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Filter MeasureTheory StatisticalMechanics Finset Critical Scaling
open scoped Topology
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (Cut location)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell (Row read)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block (Generates Contains)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Prediction (available)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex (stripBelow)

theorem meshBin_below {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    {a : ℕ → Spacing} (ha : Vanishing a) {b R : ℝ} (hb : 0 < b)
    {μ : FieldLaw 2} {c : ℕ → Cut} (hc : Generates (stripBelow b R) μ c) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ belowSites (a n) b R, x 0 ≤ -400*(screenRadius b (a n):ℤ)) ∧
      ∀ i : Row j, Measurable (fun σ => meshBin S z (a n) c j σ i) ∧
        DependsOn (fun σ => meshBin S z (a n) c j σ i) (belowSites (a n) b R : Set Site) ∧
        (∀ σ, |meshBin S z (a n) c j σ i| ≤ 1) := by
  let A (n : ℕ) : Set Site := belowSites (a n) b R
  have hlarge := (tendsto_screenRatio ha hb).eventually_ge_atTop 2
  have hA : Contains (stripBelow b R) a A := by
    intro f hf
    filter_upwards [hlarge] with n hn x hx
    exact belowSites_full hb hn (hf.2 hx)
  filter_upwards [hlarge,available hS z hc hA j] with n hn hdep
  refine ⟨belowSites_height hb hn,fun i => ?_⟩
  let F := QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh.field S z (a n)
  let g (r : Row j) : ℝ := if r = i then 1 else 0
  have hd : DependsOn (fun σ => read c j (F σ)) (A n) :=
    QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell.depends_read c j hdep
  have hm := QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell.measurable_row c j
    (F := F) (lattice_scaled hS z (a n)).1 g
  refine ⟨hm,fun σ τ he => congrArg g (hd he),?_⟩
  intro σ
  change |g (read c j (F σ))| ≤ 1
  by_cases h : read c j (F σ) = i <;> simp [g,h]

theorem layered_controls {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {d : ℝ} (hd : 0 < d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ layer : ℕ, ∀ {a : ℕ → Spacing}, Vanishing a → ∀ {r : ℝ}, 0 < r →
      let b := d/(4*(1+(layer:ℝ)))^2
      r ≤ b → ∀ᶠ n : ℕ in atTop, ∀ p : Site, ∀ᶠ m : ℕ in atTop,
        controls ν p (apertureRadius r (a n)) m (windowSize b d⁻¹) (screenRadius b (a n))
          (C*((layer:ℝ)+1)^12*(r/b)^(2+ε)) := by
  obtain ⟨ε,D,hε,hD,h⟩ := physical_controls hν
  let K := 1002+12800/d^2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨ε,D*K^6,hε,mul_pos hD (pow_pos hK _),?_⟩
  intro layer a ha r hr b hrb
  let B := windowSize b d⁻¹
  have hB := layer_windowSize hd layer
  change (B:ℝ)+1 ≤ K*((layer:ℝ)+1)^2 at hB
  have hpow := pow_le_pow_left₀ (by positivity) hB 6
  filter_upwards [h ha hr hrb B (windowSize_large ..)] with n hn p
  filter_upwards [hn p] with m hm
  refine hm.mono ?_
  calc
    _ ≤ D*(K*((layer:ℝ)+1)^2)^6*(r/b)^(2+ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD.le)
        (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
