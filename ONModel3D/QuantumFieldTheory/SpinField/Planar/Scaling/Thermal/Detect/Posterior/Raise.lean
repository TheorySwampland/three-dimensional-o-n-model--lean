module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Band

/-!
# One additional half order on the next wall
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Observable}
    {b : ℕ} {D : ℝ}

theorem Band.initial [Coupling β] (h : Band β r B F) (hC : Costs β b C A) (hr : b ≤ r)
    (hs : 8*r < s) :
    Allowed β s 2 (1 + (1 + C*A*B)) (fun i => Report.wall β s (F i)) := by
  obtain ⟨Y,hY,hy⟩ := h.common hC hr hs
  let μ := (freeCube β s).toMeasure
  have hf (i) : IsBoundedObservable (Report.wall β s (F i)) := (bounded_update
      (h.source i).bounded) _
  refine allow_first hf ?_
  have h₀ := integrable_const (μ := μ) (1:ℝ)
  have h₁ : Integrable Y μ := hY.bounded.integrable _
  have hu : Integrable (fun ω => ∑ i, |Report.wall β s (F i) ω|) μ :=
    integrable_finsetSum _ fun i _ => ((hf i).integrable _).abs
  refine (integral_mono hu (h₀.add h₁) ?_).trans ?_
  · intro ω
    let z := ∑ i, |Report.wall β s (F i) ω|
    change z ≤ 1 + Y ω
    rcases le_total z 1 with hz | hz
    · exact hz.trans (le_add_of_nonneg_right (hY.nonneg _))
    · exact ((le_self_pow₀ hz (by decide : 12 ≠ 0)).trans (hy ω)).trans
        (le_add_of_nonneg_left zero_le_one)
  · rw [integral_add' h₀ h₁, integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl hY.integral

theorem Band.step [Coupling β] (h : Band β r B F) (hC : Costs β b C A) (hr : b ≤ r) (hs : 8*r < s)
    (hk : 2 ≤ k) (hk' : k ≤ 12)
    (hd : Allowed β r k D (fun i => Report.wall β r (F i))) :
    Allowed β s (k+1) (D + (C*A*1 + 1 + C*A*B)) (fun i => Report.wall β s (F i)) := by
  obtain ⟨d,hpos,hsum,hlevel⟩ := hd
  obtain ⟨Y,hY,hy⟩ := h.common hC hr hs
  obtain ⟨Z,hZ,hz⟩ := Dominated.collect (fun i =>
    hC.dominated_later hr hs hk (h.source i) (show
      (∫ ω, power k ((d i)⁻¹ • Report.wall β r
          (F i)) ω ∂(freeCube β r).toMeasure) ≤ 1 from hlevel i))
  refine allow (by omega : 2 ≤ k+1) hpos hsum ?_
  let μ := (freeCube β s).toMeasure
  have h₀ := integrable_const (μ := μ) (1:ℝ)
  have h₁ : Integrable Y μ := hY.bounded.integrable _
  have h₂ : Integrable Z μ := hZ.bounded.integrable _
  let G (i) := power (k+1) ((d i)⁻¹ • Report.wall β s (F i))
  have hg (i) (_ : i ∈ Finset.univ) : Integrable (fun ω => d i * G i ω) μ :=
    ((power_bounded (((bounded_update (h.source i).bounded) _).smul _) _).integrable _).const_mul _

  change (∑ i, d i * ∫ ω, G i ω ∂μ) ≤ _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hg]
  refine (integral_mono (integrable_finsetSum _ hg) ((h₂.add h₀).add h₁) ?_).trans ?_
  · intro ω
    exact increase (z := fun i => Report.wall β s (F i) ω) hk hk' hpos (fun i => hz i ω) (hy ω)
  · rw [integral_add' (h₂.add h₀) h₁, integral_add' h₂ h₀, integral_const, probReal_univ, one_smul]
    exact add_le_add (add_le_add hZ.integral le_rfl) hY.integral

theorem Band.iterate [Coupling β] (h : Band β r B F) (hC : Costs β b C A) (hr : b ≤ r)
    (n : ℕ) (hn : n ≤ 10) :
    let s := 16^(n+1)*r
    Allowed β s (n+2) (spending C A B n) (fun i => Report.wall β s (F i)) := by
  have hp : 0 < r := by have := hC.lower; omega
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_one, spending, Nat.cast_zero, zero_mul, add_zero]
    exact h.initial hC hr (by omega)
  | succ n ih =>
    have hs : r ≤ 16^(n+1)*r := Nat.le_mul_of_pos_left _ (by positivity)
    have h₁ := (h.enlarge hC hr hs).step hC (hr.trans hs)
      (s := 16^(n.succ+1)*r) (by rw [pow_succ' 16 (n+1), mul_assoc]; omega)
      (by omega : 2 ≤ n+2) (by omega) (ih (by omega))
    rw [show spending C A B n + (C*A*1 + 1 + C*A*(C*B)) = spending C A B n.succ by
      unfold spending; rw [Nat.cast_succ]; ring] at h₁
    exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
