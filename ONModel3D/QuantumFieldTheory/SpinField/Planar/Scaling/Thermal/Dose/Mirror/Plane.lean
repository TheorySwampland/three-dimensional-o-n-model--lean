module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Reference

/-! One physical time and a sequence of exterior radii. The
exterior inequality uses the actual free-box costs for each radius.
Its exponent is obtained only after fixing the lattice subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Selection.Threshold Critical MeasureTheory Filter Stress.Fixed
open scoped InnerProductSpace Topology

variable {P : Fiber} {Ω η θ : P.E} {A : Chart P Ω}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {d b : ℝ}
  {n r : ℕ → ℕ} {X Y : ℕ → Observable}

def radius (b : ℝ) (j : ℕ) : ℝ := b * Real.exp (-(j:ℝ))

theorem radius_mem (hb : b ∈ Set.Ioc (0:ℝ) 1) (j : ℕ) :
    radius b j ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨mul_pos hb.1 (Real.exp_pos _),(mul_le_of_le_one_right hb.1.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))).trans hb.2⟩

theorem radius_power (hb : 0 < b) (j : ℕ) (d : ℝ) :
    radius b j ^ (-d) = b^(-d) * (Real.exp d)^j := by
  rw [radius,Real.mul_rpow hb.le (Real.exp_pos _).le,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,neg_mul_neg,Real.exp_natCast_mul]

structure Plane (A : Chart P Ω) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (n : ℕ → ℕ) (X : ℕ → Observable) (η : P.E) : Prop where
  invariant : η ∈ P.invariant
  vacuum : Tendsto (fun i => ∫ σ, X i σ ∂ν.toMeasure) atTop (𝓝 ⟪η,Ω⟫_ℝ)
  outer : ∃ b ∈ Set.Ioc (0:ℝ) 1, ∃ C > (0:ℝ), ∃ D : Set P.E, Dense D ∧
    ∀ j : ℕ, ∀ z ∈ D, ∀ M : ℝ, (∀ᶠ i in atTop,
      prediction (X i) ⌊radius b j * n i⌋₊ ≤ M) →
      |⟪η,z⟫_ℝ| ≤ C * M * ‖A.test j z‖

theorem Plane.exterior (h : Plane A ν n X η) (hx : Packet ν d n r X) :
    A.Exterior d η := by
  obtain ⟨b,hb,C,hC,D,hD,hbnd⟩ := h.outer
  obtain ⟨B,hB,hg⟩ := hx.growth
  refine ⟨C * (B * b^(-d)),by have := hb.1; positivity,?_⟩
  intro j z
  have hr := radius_mem hb j
  refine hD.induction (P := fun y => |⟪η,y⟫_ℝ| ≤
    C * (B * b^(-d)) * (Real.exp d)^j * ‖A.test j y‖) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) z
  intro y hy
  refine (hbnd j y hy _ (hg _ hr.1 hr.2)).trans_eq ?_
  rw [radius_power hb.1]
  ring

theorem Plane.centered (h : Plane A ν n X η) (hx : Packet ν d n r X) :
    ⟪η,Ω⟫_ℝ = 0 :=
  tendsto_nhds_unique h.vacuum
    (tendsto_const_nhds.congr (fun i => (hx.test i).center.symm))

theorem Plane.collinear [CompleteSpace P.E] (hg : Gap P Ω d)
    (hx : Packet ν d n r X) (hy : Packet ν d n r Y)
    (h : Plane A ν n X η) (h' : Plane A ν n Y θ) (hθ : θ ≠ 0) :
    ∃ c : ℝ, η = c • θ := by
  obtain ⟨x,hx',hex⟩ := (h.exterior hx).radial hg h.invariant (h.centered hx)
  obtain ⟨y,hy',hey⟩ := (h'.exterior hy).radial hg h'.invariant (h'.centered hy)
  have hn : y ≠ 0 := by
    intro he
    apply hθ
    apply ext_inner_right ℝ
    intro z
    simpa only [he,inner_zero_left] using (hey z).symm
  obtain ⟨c,hc⟩ := hg.collinear hx' hy' hn
  refine ⟨c,ext_inner_right ℝ fun z => ?_⟩
  rw [← hex,hc,real_inner_smul_left,hey,real_inner_smul_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
