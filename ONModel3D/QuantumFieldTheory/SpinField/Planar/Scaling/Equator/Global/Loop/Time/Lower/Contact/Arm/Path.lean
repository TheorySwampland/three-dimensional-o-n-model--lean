module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Slice
public import UniqueCFT.Entropy.Pulse.PathArm
public import UniqueCFT.Entropy.Pulse.Position
import UniqueCFT.Geometry.Pulse.ArmCausal
import UniqueCFT.Geometry.Pulse.ArmSlice

/-! Compact interior tests for the actual moving arms of a retained word. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Metric UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Ω : H} {S : System H}

private theorem arm_tests (hΩ : ‖Ω‖ = 1) (hl : Local S.net.alg)
    (hm : PlanarLocal (planeNet S.net)) (hr : PlanarRigid Ω (planeNet S.net))
    (hh : HorizontalRemoval S.net) (hp : Propagates S.net)
    {R L K : ℝ} {b c : ℝ → ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hK : 0 ≤ K) (hk : K*R < 1)
    (hc : ∀ t, HasDerivAt c (2*b t) t) (hb : ∀ x y, |b x - b y| ≤ K * |x-y|)
    (hc₀ : c 0 = 0) (hb₀ : b 0 = 0) (right : Bool) :
    Nonempty (CompactTests S.net (arm R L right b c)) := by
  rcases hL.eq_or_lt with h | h
  · obtain rfl := h
    apply slice_tests hΩ hl hm hr hh hp (isOpen_arm _ _ _ _ _)
      ⟨fun _ => 0,0,zero_lt_one,LipschitzWith.const 0⟩
    intro x hx
    obtain ⟨hx,hx',_⟩ := (show x ∈ rawArm R 0 right b c from interior_subset hx)
    exact False.elim ((lt_irrefl _) (hx.2.1.trans (by simpa [hb₀] using hx')))
  obtain ⟨f,hf⟩ := exists_slice_cap hR h hK hk hc hb hc₀ hb₀ right
  have hbl : LipschitzWith ⟨K,hK⟩ b := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [Real.dist_eq]
    exact hb x y
  exact slice_tests hΩ hl hm hr hh hp (isOpen_arm _ _ _ _ _) f
    (arm_causal hf h hR (continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt)
      hbl.continuous hc₀ hb₀)

/-- Both sides of the path use the same planar and spacelike propagation
laws, with the left word read backwards. -/
theorem path_tests (hΩ : ‖Ω‖ = 1) (hl : Local S.net.alg)
    (hm : PlanarLocal (planeNet S.net)) (hr : PlanarRigid Ω (planeNet S.net))
    (hh : HorizontalRemoval S.net) (hp : Propagates S.net)
    {R h τ k : ℝ} (s : Speed R h τ k) (right : Bool) (w : Path) :
    Nonempty (CompactTests S.net (pathArm R h τ k right w)) := by
  let q := if right then w else w.reverse
  have he := before k q s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  exact arm_tests hΩ hl hm hr hh hp s.radius (duration_nonneg s.step.le q)
    (abs_nonneg k) ((mul_comm _ _).trans_lt s.subluminal)
    (hasDerivAt_pathDrift h τ k q) (fun x y => pathBend_sub_le k q x y s.step s.shoulder s.short)
    he.2 he.1 right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
