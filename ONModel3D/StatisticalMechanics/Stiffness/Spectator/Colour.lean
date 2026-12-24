module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Integral
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Rest

/-! The two colours of a rotated plane and a third colour form one gas of loops. The
third colour is given an arbitrary weight on the loops which avoid the site
that carries the field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J₀ J : E → ℝ} {h : I → ℝ} {t : E → ℝ}

/-- The loops on the graph of the spins and the additional site. -/
abbrev Ring (I E : Type) : Type := Loop ((E ⊕ I) × Bool)

/-- The counts of the departures on this graph. -/
def ringVisits (u v : E → I) : Ring I E → Option I → ℕ := loopVisits (source (head u) (tail v))

/-- The weight of the loops with an imaginary rotation. -/
def ringWeight (u v : E → I) (A a : E ⊕ I → ℝ) : Ring I E → ℝ≥0∞ :=
  loopWeight (source (head u) (tail v)) (target (head u) (tail v)) (dart A a)

/-- The gas of loops on this graph. -/
def gas (u v : E → I) (ρ : Ring I E → ℝ≥0∞) (F : (Option I → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  soup (ringVisits u v) ρ F 0

omit [Fintype I] [Fintype E] in
theorem gas_const_mul (ρ : Ring I E → ℝ≥0∞) (r : ℝ≥0∞) (F : (Option I → ℕ) → ℝ≥0∞) :
    gas u v ρ (fun m => r * F m) = r * gas u v ρ F := soup_const_mul _ _

/-- The loops which avoid the additional site. -/
def free (u v : E → I) (ρ : Ring I E → ℝ≥0∞) (l : Ring I E) : ℝ≥0∞ :=
  if ringVisits u v l none = 0 then ρ l else 0

/-- The radii in one plane, with a prescribed value at the additional site. -/
def disc (a b : Fin N) (r : ℝ) (σ : I → Spin N) (o : Option I) : ℝ :=
  o.elim r fun i => radius a b (σ i)

theorem planePart_gas (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) :
    planePart a b u v J h t σ = gas u v (ringWeight u v (Sum.elim J h) (Sum.elim t 0))
      (radial (disc a b 1 σ)) := by
  have hA (k : E ⊕ I) : 0 ≤ (Sum.elim J h : E ⊕ I → ℝ) k := by
    cases k with
    | inl e => exact hJ e
    | inr i => exact hh i
  have h0 (o : Option I) : 0 ≤ disc a b 1 σ o := by
    cases o with
    | none => exact zero_le_one
    | some i => exact radius_nonneg _
  have h1 (o : Option I) : disc a b 1 σ o ≤ 1 := by
    cases o with
    | none => exact le_rfl
    | some i => exact radius_le_one _
  have hc : coupling a b u v J h σ = fun k => (Sum.elim J h : E ⊕ I → ℝ) k *
      (disc a b 1 σ (head u k) * disc a b 1 σ (tail v k)) := by
    funext k
    cases k <;> simp [coupling, disc, head, tail]
  rw [planePart, hc]
  exact angle_loops u v hA _ h0 h1

omit [Fintype E] [DecidableEq I] in
theorem axial_none (σ : I → Spin N) {q : Option I → ℕ} (hq : q none ≠ 0) :
    axial (component c σ) q = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
  simp [component, hq]

omit [Fintype E] in
/-- The third component does not see the loops through the additional site. -/
theorem gas_free (ρ : Ring I E → ℝ≥0∞) (σ : I → Spin N) :
    gas u v ρ (axial (component c σ)) = gas u v (free u v ρ) (axial (component c σ)) := by
  refine congrFun (soup_congr_support (Q := fun q => q none ≠ 0) (fun q hq => axial_none σ hq)
    (fun q l hq => ?_) fun l => ?_) 0
  · simp [hq]
  · by_cases hl : ringVisits u v l none = 0
    · exact .inl (by simp [free, hl])
    · exact .inr fun m => by simp [hl]

omit [Fintype E] [DecidableEq I] in
theorem measurable_axial (q : Option I → ℕ) :
    Measurable fun σ : I → Spin N => axial (component c σ) q := by
  refine Finset.measurable_prod _ fun o _ => ?_
  have hc : Continuous fun σ : I → Spin N => component c σ o := by
    cases o with
    | none => exact continuous_const
    | some i => exact continuous_axis i c
  exact ((hc.pow 2).measurable.ennreal_ofReal.pow_const _).mul measurable_const

omit [Fintype E] [DecidableEq I] in
theorem measurable_radial (r : ℝ) (q : Option I → ℕ) :
    Measurable fun σ : I → Spin N => radial (disc a b r σ) q := by
  refine Finset.measurable_prod _ fun o _ => ?_
  have hc : Continuous fun σ : I → Spin N => disc a b r σ o := by
    cases o with
    | none => exact continuous_const
    | some i => exact (continuous_radius a b).comp (continuous_apply i)
  exact (hc.measurable.ennreal_ofReal.pow_const _).mul measurable_const

theorem measurable_gas (ρ : Ring I E → ℝ≥0∞) :
    Measurable fun σ : I → Spin N => gas u v ρ (axial (component c σ)) :=
  measurable_soup measurable_axial 0

/-- The moments of the three colours at fixed other components. -/
def moments (a b c : Fin N) (u v : E → I) (J₀ : E → ℝ) (m : Option I → ℕ) : ℝ≥0∞ :=
  ((m none).factorial : ℝ≥0∞)⁻¹ * ∫⁻ σ, ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ)) *
    discRead b c (fun i => m (some i)) σ ∂prior I N

/-- The integral with an imaginary rotation of the first plane and a prescribed
weight on the loops of the third colour. -/
def colour (a b c : Fin N) (u v : E → I) (J₀ J : E → ℝ) (h : I → ℝ) (t : E → ℝ)
    (ρ : Ring I E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ σ, ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ)) *
    (gas u v ρ (axial (component c σ)) * planePart a b u v J h t σ) ∂prior I N

omit [DecidableEq I] in
/-- The joint moments of the plane and the third component. -/
theorem lintegral_three (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q m : Option I → ℕ)
    (hq : q none = 0) : ∫⁻ σ, ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ)) *
      (axial (component c σ) q * radial (disc a b 1 σ) m) ∂prior I N =
        moments a b c u v J₀ (m + q) := by
  let R (σ : I → Spin N) := ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ))
  let q' (i : I) := q (some i)
  let m' (i : I) := m (some i)
  have hR : Measurable R := (continuous_rest.rexp).measurable.ennreal_ofReal
  have hv1 (σ x) : R (place hab σ x) = R σ := congrArg (fun y => ENNReal.ofReal (Real.exp y))
    (rest_congr hab hac hbc fun i k ha hb _ => place_other hab σ x i k ha hb)
  have hv2 (σ x) : R (place hbc σ x) = R σ := congrArg (fun y => ENNReal.ofReal (Real.exp y))
    (rest_congr hab hac hbc fun i k _ hb hc => place_other hbc σ x i k hb hc)
  have hc (σ x) : axisRead c q' (place hab σ x) = axisRead c q' σ := by
    simp only [axisRead, place_other hab σ x _ c hac.symm hbc.symm]
  have ha (σ : I → Spin N) : axial (component c σ) q = axisRead c q' σ := by
    simp [axial, axisRead, Fintype.prod_option, component, hq, half, q']
  have hr (σ : I → Spin N) : radial (disc a b 1 σ) m =
      ((m none).factorial : ℝ≥0∞)⁻¹ * discRead a b m' σ := by
    rw [radial, Fintype.prod_option, discRead]
    refine congrArg₂ (· * ·) (by simp [disc]) (Finset.prod_congr rfl fun i _ => ?_)
    rw [ENNReal.ofReal_pow (radius_nonneg _), ← pow_mul]
    rfl
  have h1 := lintegral_pair hab (F := fun σ => R σ * axisRead c q' σ)
    (hR.mul (measurable_axisRead q')) (fun σ x => by rw [hv1, hc]) 0 m'
  have h2 := lintegral_pair hbc hR hv2 m' q'
  have h0 (σ : I → Spin N) : axisRead a 0 σ = 1 := by simp [axisRead, half]
  simp only [h0, one_mul, zero_add] at h1
  have hM : Measurable fun σ : I → Spin N => R σ * axisRead c q' σ * discRead a b m' σ :=
    (hR.mul (measurable_axisRead q')).mul (measurable_discRead m')
  change ∫⁻ σ, R σ * _ ∂prior I N = _
  have he (σ : I → Spin N) : R σ * (axial (component c σ) q * radial (disc a b 1 σ) m) =
      ((m none).factorial : ℝ≥0∞)⁻¹ * (R σ * axisRead c q' σ * discRead a b m' σ) := by
    rw [ha, hr]
    ring
  simp only [he]
  rw [lintegral_const_mul _ hM, ← h1, moments]
  simp only [Pi.add_apply, hq, add_zero]
  refine congrArg _ (Eq.trans ?_ h2)
  exact lintegral_congr fun σ => by ring

omit [Fintype E] in
/-- Two independent gases at each configuration, integrated over the spins. -/
theorem lintegral_two [Finite E] {R : (I → Spin N) → ℝ≥0∞} (hR : Measurable R)
    {X Y : (I → Spin N) → (Option I → ℕ) → ℝ≥0∞} (hX : ∀ q, Measurable fun σ => X σ q)
    (hY : ∀ m, Measurable fun σ => Y σ m) (ρ κ : Ring I E → ℝ≥0∞) :
    ∫⁻ σ, R σ * (gas u v ρ (X σ) * gas u v κ (Y σ)) ∂prior I N =
      gas u v κ fun m => gas u v ρ fun q => ∫⁻ σ, R σ * (X σ q * Y σ m) ∂prior I N := by
  have h1 (σ : I → Spin N) : R σ * (gas u v ρ (X σ) * gas u v κ (Y σ)) =
      gas u v κ fun m => gas u v ρ fun q => R σ * (X σ q * Y σ m) := by
    have e1 (m : Option I → ℕ) : gas u v ρ (fun q => R σ * (X σ q * Y σ m)) =
        (R σ * gas u v ρ (X σ)) * Y σ m := by
      have e : (fun q => R σ * (X σ q * Y σ m)) = fun q => (R σ * Y σ m) * X σ q :=
        funext fun q => by ring
      rw [e, gas_const_mul]
      ring
    simp only [e1]
    rw [gas_const_mul, mul_assoc]
  have hm (m q : Option I → ℕ) : Measurable fun σ => R σ * (X σ q * Y σ m) :=
    hR.mul ((hX q).mul (hY m))
  simp only [h1]
  unfold gas
  rw [lintegral_soup fun m => measurable_soup (hm m) 0]
  exact congrArg (fun G => soup (ringVisits u v) κ G 0) (funext fun m => lintegral_soup (hm m) 0)

/-- The three colours form one gas of loops. -/
theorem colour_gas (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (ρ : Ring I E → ℝ≥0∞) :
    colour a b c u v J₀ J h t ρ = gas u v
      (ringWeight u v (Sum.elim J h) (Sum.elim t 0) + free u v ρ) (moments a b c u v J₀) := by
  have hR : Measurable fun σ : I → Spin N => ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ)) :=
    (continuous_rest.rexp).measurable.ennreal_ofReal
  have hf (σ : I → Spin N) : gas u v ρ (axial (component c σ)) =
      gas u v (free u v ρ) (axial (component c σ)) := gas_free ρ σ
  simp only [colour, planePart_gas hJ hh, hf]
  rw [lintegral_two hR measurable_axial (measurable_radial 1)]
  rw [gas, gas, soup_superpose]
  refine congrArg (fun G => soup (ringVisits u v) _ G 0) (funext fun m => ?_)
  refine soup_congr_reach (P := fun q => q none = 0) rfl (fun q l hl hq => ?_) fun q hq =>
    lintegral_three hab hac hbc q m hq
  have h0 : ringVisits u v l none = 0 := by
    by_contra hc
    exact hl (by simp [free, hc])
  simp [hq, h0]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
