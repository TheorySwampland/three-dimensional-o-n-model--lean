module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Prediction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Coarse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Along

/-! Power gain for the unscreened prediction of each ordinary residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Filter Terminal

variable {N : ℕ+} {β A ε b η C C₀ c α : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k n : ℕ} {p : ℤ} {M : Mesh A R r p ε}

theorem Mesh.one_gain (M : Mesh A R r p ε) (l : Fin M.B) (hd : M.d l ≠ 1)
    (hc : 0 < c) (hη : η ≤ ε*c/4) (hr : C ≤ (r:ℝ)^(ε*c)) :
    C * ((R:ℝ)/M.w l)^(2*η) * ((M.d l:ℝ)/M.w l)^c ≤ (r:ℝ)^(-2*(ε*c)) := by
  have hu : (r:ℝ)^(A-3) ≤ (R:ℝ)/M.w l := M.ratio_ge (some l)
  have hw := Nat.cast_pos (α := ℝ) |>.mpr (M.width_pos l)
  have hR := Nat.cast_pos (α := ℝ) |>.mpr M.scales.radius
  have h := Nat.cast_pos (α := ℝ) |>.mpr M.scales.r_pos
  have hs := (div_le_iff₀' hw).mpr (M.side_small l hd : (M.d l:ℝ) ≤
    M.w l * ((R:ℝ)/M.w l)^(-ε))
  have h₁ := mul_pos M.positive hc
  have h₂ : 2*η + -ε*c ≤ -(ε*c)/2 := by linarith
  have h₃ : 1 ≤ (R:ℝ)/M.w l := (one_le_div hw).mpr (Nat.cast_le.mpr (M.width_le l))
  have ht := Real.rpow_le_rpow_of_nonpos (by positivity) hu (by linarith : -(ε*c)/2 ≤ 0)
  rw [← Real.rpow_mul h.le] at ht
  rw [mul_assoc]
  refine exp_mul M.scales.r_pos hr (le_trans ?_ ht) (by positivity) ?_
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs hc.le)
      (by positivity)).trans ?_
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le h₃ h₂
  · linarith [mul_le_mul_of_nonneg_right M.scales.large h₁.le]

/-- At one site the ordinary correction has a high-frequency row. Its whole
layer prediction tends to zero with a power independent of the moment. -/
theorem layer_prediction (h : Setting β ν i j) (hl : FineLayer i j ν)
    (hA : 10 ≤ A) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ α > (0:ℝ), ∃ k₀ : ℕ, ∃ η₁ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∀ n ≥ 1,
        Along i j ν η C₀ fun R r => ∀ {p : ℤ} {M : Mesh A R r p ε} (P : Basis M k b)
          (l : Fin M.B), Predicted ν p (M.S l)
            (signalAt i j ν R - P.projected (signalAt i j ν R)) n ((r:ℝ)^(-2*α)) := by
  obtain ⟨c, hc, hl⟩ := hl
  obtain ⟨k₀, η₀, hη₀, h₁⟩ := hl ε hε hε'
  have hα := mul_pos hε hc
  refine ⟨ε*c, hα, k₀, min η₀ (ε*c/4), lt_min hη₀ (by positivity),
    fun η hη hη' C₀ b k hk n hn => ?_⟩
  obtain ⟨C, _, N₀, hh⟩ := h₁ η hη (hη'.trans (min_le_left _ _)) C₀ b k hk (2*n) (by omega)
  refine (((Along.radius hh).both (Along.order (exp_const C hα))).both
    (Along.order ((Mesh.refinement hA hε).and (Scales.shrink hA N₀)))).mono ?_
  rintro R r ⟨⟨hR, hr⟩, hm, hs⟩ p M P l
  by_cases hd : M.d l = 1
  · refine Predicted.zero hn fun x hx => ?_
    change signalAt i j ν R x - P.projected (signalAt i j ν R) x = 0
    rw [← P.read_high h hx, hd]
    funext σ
    rw [read_single h]
    simp [P.unit_kernel]
  have hw := (Nat.mul_le_mul_left N₀ (M.depths l).2).trans (hs M.scales)
  have hq := hR (M.w l) (M.width_pos l) (M.width_le l) hw p (origin p) (M.d l) _
    (P.low _ (M.side_pos l)).complement ((hm M).side _ hd) (M.side_small l hd)
  have he := M.one_gain l hd hc (hη'.trans (min_le_right _ _)) hr
  have hX (x) := (signal_bound i j ν R x).sub (P.projected_bounded (signal_bound i j ν R) x)
  exact Predicted.of_rows hn (M.range l) hX (fun _ hx => P.read_high h hx) (hq.trans he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
