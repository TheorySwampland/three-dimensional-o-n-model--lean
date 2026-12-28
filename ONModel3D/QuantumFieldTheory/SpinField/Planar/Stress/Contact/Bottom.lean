module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.WidthBound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! The innermost lattice contribution is estimated with the original
two-point normalization. All tests can overlap the measured stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open Shell (stencilSize stencil_nonneg)

variable {L ζ R d U C : ℝ} {k j : ℕ} {c : Part} {w : Width}
    {T : Tensor} {X Z : Observable} {bottom : Bool}

theorem packetMoment_add (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hZ : IsBoundedObservable Z)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) (x : Site)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) :
    packetMoment ν (X + Z) z b l x Y g =
      packetMoment ν X z b l x Y g + packetMoment ν Z z b l x Y g := by
  have h := packet_bounded z b l Y g
  simp only [packetMoment, Pi.add_apply, add_mul]
  exact integral_add (((hX.translate x).mul h).integrable ν)
    (((hZ.translate x).mul h).integrable ν)

theorem packetMoment_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℝ)
    (X : Observable) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin n → Fin 2) (x : Site) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) :
    packetMoment ν (r • X) z b l x Y g = r * packetMoment ν X z b l x Y g := by
  simp only [packetMoment, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem LayerEstimate.add {C' : ℝ}
    (hX : IsBoundedObservable X) (hZ : IsBoundedObservable Z)
    (h : LayerEstimate ν X z n b R d ζ C j bottom)
    (h' : LayerEstimate ν Z z n b R d ζ C' j bottom) :
    LayerEstimate ν (X + Z) z n b R d ζ (C + C') j bottom := by
  intro x Y g l u A hy hu hf
  rw [packetMoment_add ν hX hZ, add_mul, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (h x Y g l u A hy hu hf) (h' x Y g l u A hy hu hf))

theorem readPart_bond (hD : Calibrated ν Δ B z D) (b : Spacing)
    (k : ℕ) (T : Tensor) (c : Part) (w : Width) :
    let m := widthRadius D k c w
    readPart Δ B z D b k T c w = bondFactor Δ B z D b k c w •
      ((m.val : ℝ)^3 • template Δ B z m (component T c)) := by
  have hm : ((widthRadius D k c w).val : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (widthRadius D k c w).pos.ne'
  dsimp only
  rw [hD.readPart_factor_component, bondFactor]
  simp only [← mul_smul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hm, one_pow, mul_one]

theorem bottom_part_estimate (hD : Calibrated ν Δ B z D)
    (ha : Vanishing a) (hζ : 0 < ζ) (hL : 1 ≤ L)
    (hm : ∃ U : ℝ, 0 < U ∧ ∀ᶠ b : Spacing in atBot, MarkedEstimate ν z n b R d U)
    (T : Tensor) (c : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j w,
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j true →
        LayerEstimate ν (readPart Δ B z D (a k) k T c w) z n (a k) R d ζ C j true := by
  obtain ⟨U, hU, hm⟩ := hm
  obtain ⟨C, hC, hc⟩ := bondFactor_bound hD ha hζ hL c
  have ht := stencil_nonneg Δ B (component T c)
  refine ⟨C * ((stencilSize Δ B (component T c) + 1) * U), by positivity, ?_⟩
  filter_upwards [hc, (Ratio.tendsto_atBot_of_vanishing ha).eventually hm]
    with k hk hm' j w hj x Y g l u A hy hu _
  have hw := layer_width_le hL hj.1 c
  have hp := hm'.template_packet (Δ := Δ) (B := B) (widthRadius D k c w) (component T c)
    l hy (fun i => hw.trans (hu i))
  have hcost := hy.cost_nonneg d
  have hplus := hp.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (mul_nonneg hU.le hcost))
  have hq := hk j w hj
  have hh := shellSize_pos j
  rw [readPart_bond hD, packetMoment_smul, packetMoment_smul, abs_mul,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((widthRadius D k c w).val : ℝ)^3)]
  refine (mul_le_mul hq hplus (by positivity) (by positivity)).trans_eq ?_
  ring

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
