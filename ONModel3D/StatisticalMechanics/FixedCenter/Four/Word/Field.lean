module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Profile

/-! The angular field and the observable inserted into its pressure derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

def observe (G : Graph N V E) (s : ℝ) (q : XY.Charge (Table V E))
    (x : Snapshot N V E) : ℝ := XY.re (q (View.phase G s x))

variable [Fintype J]

def tilt (G : Graph N V E) (s : ℝ) (ξ : J → XY.Charge (Table V E)) (b : J → ℝ)
    (x : Snapshot N V E) : ℝ :=
  XY.angleWeight ξ b 1 (View.phase G s x)

def inserted (G : Graph N V E) (s : ℝ) (ξ : J → XY.Charge (Table V E)) (b : J → ℝ)
    (q : XY.Charge (Table V E)) (x : Snapshot N V E) : ℝ :=
  observe G s q x * tilt G s ξ b x

variable [Fintype V] [Fintype E] (G : Graph N V E) (s : ℝ)
  (ξ : J → XY.Charge (Table V E)) (b : J → ℝ) (q : XY.Charge (Table V E))

theorem measurable_observe : Measurable (observe G s q) :=
  (XY.continuous_re.comp (map_continuous q)).measurable.comp (View.measurable_phase G s)

omit [Fintype V] [Fintype E] in
theorem observe_le (x : Snapshot N V E) : |observe G s q x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

theorem measurable_tilt : Measurable (tilt G s ξ b) :=
  (XY.continuous_angleWeight _ _ _).measurable.comp (View.measurable_phase G s)

omit [Fintype V] [Fintype E] in
theorem tilt_pos (x : Snapshot N V E) : 0 < tilt G s ξ b x := Real.exp_pos _

theorem integrable_tilt : Integrable (tilt G s ξ b) (G.snap s) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (XY.continuous_angleWeight ξ b 1).continuousOn
  exact Integrable.of_bound (measurable_tilt G s ξ b).aestronglyMeasurable C
    (ae_of_all _ fun x => hC (View.phase G s x) (Set.mem_univ _))

theorem measurable_inserted : Measurable (inserted G s ξ b q) :=
  (measurable_observe G s q).mul (measurable_tilt G s ξ b)

omit [Fintype V] [Fintype E] in
theorem inserted_abs (x : Snapshot N V E) : |inserted G s ξ b q x| ≤ tilt G s ξ b x := by
  rw [inserted, abs_mul, abs_of_pos (tilt_pos G s ξ b x)]
  exact mul_le_of_le_one_left (tilt_pos G s ξ b x).le (observe_le G s q x)

theorem integrable_inserted : Integrable (inserted G s ξ b q) (G.snap s) :=
  (integrable_tilt G s ξ b).mono' (measurable_inserted G s ξ b q).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact inserted_abs G s ξ b q x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
