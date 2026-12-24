module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Circle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! At zero field two hidden axes can be exchanged, so the fourth moment of
the transverse pair may be computed in a plane which contains no field,
uniform-phase-diagram/arm/conditional.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram Plane
open LayerBridge.Capacity (exchange mean_mono mean_const_mul)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ}

/-- Exchange the coordinates `a` and `c`. -/
def swapSpin (a c : Fin N) : Spin N ≃ₜ Spin N :=
  rotateSpin (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a c))

theorem swapSpin_apply (s : Spin N) (k : Fin N) :
    (swapSpin a c s).val k = s.val (Equiv.swap a c k) := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a c) s.val) k = _
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem mean_swap (F : (I → Spin N) → ℝ) :
    mean (exchange u v J) (fun σ => F (fun i => swapSpin a c (σ i))) = mean (exchange u v J) F := by
  let S (σ : I → Spin N) : I → Spin N := fun i => swapSpin a c (σ i)
  have hm : MeasurePreserving S (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => swapSpin a c) (fun _ => rotateSpin_measurePreserving _)
  have he (σ : I → Spin N) : exchange u v J (S σ) = exchange u v J σ := by
    refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
    exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a c)).inner_map_map _ _
  have hS : MeasurableEmbedding S :=
    (Homeomorph.piCongrRight fun _ : I => swapSpin a c).measurableEmbedding
  rw [mean, mean]
  congr 1
  refine Eq.trans ?_ (hm.integral_comp hS fun σ => F σ * Real.exp (exchange u v J σ))
  exact integral_congr_ae (.of_forall fun σ => by simp only [he]; rfl)

theorem radius_swap (hab : a ≠ b) (hcb : c ≠ b) (s : Spin N) :
    radius a b (swapSpin a c s) = radius c b s := by
  rw [← sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _), radius_sq hab, radius_sq hcb,
    swapSpin_apply, swapSpin_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm
      hcb.symm]

theorem pair_swap (hab : a ≠ b) (hcb : c ≠ b) (σ : I → Spin N) (i j : I) :
    pair a b u v J 0 (fun i => swapSpin a c (σ i)) i j = pair c b u v J 0 σ i j := by
  have hc : coupling a b u v J 0 (fun i => swapSpin a c (σ i)) = coupling c b u v J 0 σ := by
    funext k
    cases k <;> simp [coupling, radius_swap hab hcb]
  simp only [pair, radius_swap hab hcb, bracket, hc]

/-- Four readings of two transverse coordinates. -/
def quadruple (c b : Fin N) (i j : I) (σ : I → Spin N) : ℝ :=
  (σ i).val c * (σ i).val b * ((σ j).val c * (σ j).val b)

omit [Fintype I] in
theorem continuous_quadruple (c b : Fin N) (i j : I) : Continuous (quadruple c b i j) := by
  have hc (i : I) (k : Fin N) : Continuous fun σ : I → Spin N => (σ i).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  exact ((hc i c).mul (hc i b)).mul ((hc j c).mul (hc j b))

theorem energy_zero : Plane.energy a u v J 0 0 = exchange (N := N) u v J := by
  funext σ
  simp [Plane.energy, projection]

theorem continuous_pair_reading (h : I → ℝ) (i j : I) :
    Continuous fun σ : I → Spin N => pair a b u v J h σ i j := by
  have hr (i : I) : Continuous fun σ : I → Spin N => radius a b (σ i) :=
    (continuous_radius a b).comp (continuous_apply i)
  exact ((hr i).mul (hr j)).mul (continuous_bracket
    (F := fun _ x => XY.im (x i) * XY.im (x j))
      (((continuous_im i).mul (continuous_im j)).comp continuous_snd))

/-- The zero-field fourth moment. -/
theorem mean_pair_pow_le (hJ : ∀ e, 0 ≤ J e) (hab : a ≠ b) (hcb : c ≠ b) (i j : I) :
    2 * mean (exchange u v J) (fun σ => pair a b u v J 0 σ i j ^ 4) ≤
      mean (exchange (N := N) u v J) (quadruple c b i j) := by
  rw [← mean_swap (a := a) (c := c)]
  simp only [pair_swap hab hcb]
  have hb := mean_bracket (I := I) (E := E) (u := u) (v := v) (J := J) (h := 0) (U := 0) hcb
    (fun _ _ => rfl) continuous_const (continuous_quadruple c b i j)
  rw [energy_zero] at hb
  rw [← hb, ← mean_const_mul]
  have hF : Continuous (Function.uncurry fun (σ : I → Spin N) (x : I → Circle) =>
      quadruple c b i j (place hcb σ x)) :=
    (continuous_quadruple c b i j).comp (continuous_place hcb)
  refine mean_mono (continuous_exchange u v J)
    (continuous_const.mul ((continuous_pair_reading 0 i j).pow 4)) (continuous_bracket hF)
      fun σ => ?_
  refine (pair_pow_le hJ σ i j).trans_eq ?_
  simp only [double, quadruple, place_first, place_second]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
