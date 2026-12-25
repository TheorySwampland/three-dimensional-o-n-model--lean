module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Plane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Real

/-! One label of a colour plane is joined to the other labels of the plane, at given
squared radii and in the presence of a reading of the transverse colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open StatisticalMechanics.LeeYang (mean partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Reading Z act mix measurable_act)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord Transverse spinProj
  continuous_spinProj)
open Duration.Cut Graph.Bridge
open MvPolynomial (X C pderiv rename)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {q : I → ℝ} {G G' : (I → Transverse i j) → ℝ}

/-- The planar coordinates at the squared radii `q`. -/
def plane (i j : Fin N) (q : I → ℝ) (σ : I → Spin N) (x : I) : ℂ := (√(q x) : ℂ) * coord i j (σ x)

/-- The transverse coordinates at the squared radii `q`. -/
def across (i j : Fin N) (q : I → ℝ) (σ : I → Spin N) (x : I) : Transverse i j :=
  √(q x) • (spinProj i j (σ x)).val

/-- The mean of a planar polynomial and a transverse reading at the squared radii `q`. -/
def level (u v : E → I) (J : E → ℝ) (i j : Fin N) (G : (I → Transverse i j) → ℝ)
    (f : Duration.Cut.Poly I) (q : I → ℝ) : ℝ :=
  mean (exchange u v (dim u v J q)) fun σ => (planar (plane i j q σ) f).re * G (across i j q σ)

omit [Fintype I] in
theorem continuous_plane (i j : Fin N) (f : Duration.Cut.Poly I) :
    Continuous fun p : (I → ℝ) × (I → Spin N) => planar (plane i j p.1 p.2) f :=
  (continuous_planar f).comp (continuous_pi fun x =>
    (Complex.continuous_ofReal.comp ((continuous_apply x).comp continuous_fst).sqrt).mul
      ((continuous_coord i j).comp ((continuous_apply x).comp continuous_snd)))

omit [Fintype I] in
theorem continuous_across (i j : Fin N) :
    Continuous fun p : (I → ℝ) × (I → Spin N) => across i j p.1 p.2 :=
  continuous_pi fun x => (((continuous_apply x).comp continuous_fst).sqrt).smul
    (continuous_subtypeVal.comp ((continuous_spinProj i j).comp
      ((continuous_apply x).comp continuous_snd)))

theorem continuous_level (hG : Continuous G) (f : Duration.Cut.Poly I) :
    Continuous (level u v J i j G f) := by
  have he := (continuous_dimmed N u v J).rexp
  refine (continuous_average (((Complex.continuous_re.comp (continuous_plane i j f)).mul
    (hG.comp (continuous_across i j))).mul he)).div (continuous_average he) fun q => ?_
  exact (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := dim u v J q) N)).ne'

theorem level_sub (hG : Continuous G) (hG' : Continuous G') (f : Duration.Cut.Poly I) (q : I → ℝ) :
    level u v J i j (fun τ => G τ - G' τ) f q = level u v J i j G f q - level u v J i j G' f q := by
  have hc {G : (I → Transverse i j) → ℝ} (hG : Continuous G) : Continuous fun σ : I → Spin N =>
      (planar (plane i j q σ) f).re * G (across i j q σ) :=
    (Complex.continuous_re.comp ((continuous_plane i j f).comp (by fun_prop :
      Continuous fun σ : I → Spin N => (q, σ)))).mul (hG.comp ((continuous_across i j).comp
        (by fun_prop : Continuous fun σ : I → Spin N => (q, σ))))
  have h := LayerBridge.Capacity.mean_sub (exchange u v (dim u v J q)) (hc hG) (hc hG')
    (continuous_exchange (u := u) (v := v) (J := dim u v J q) N)
  rw [level, level, level, ← h]
  exact congrArg _ (funext fun σ => mul_sub _ _ _)

theorem moment_eq (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : 0 ≤ q) (f : Duration.Cut.Poly I) :
    moment (stretch (graph u v J hJ) q) h (fun τ => G (dilate i j q τ)) (dye q f) =
      level u v J i j G f q * partition (N := N) (exchange u v (dim u v J q)) := by
  have hz := (LeeYang.partition_pos (continuous_exchange (u := u) (v := v)
    (J := dim u v J q) N)).ne'
  rw [level, mean, div_mul_cancel₀ _ hz]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (planar (fun x => coord i j (σ x)) (dye q f)).re * _ * _ = _
  rw [planar_dye hq]
  rfl

theorem level_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : 0 ≤ q) (hG : Continuous G) (h₀ : 0 ≤ G)
    (f : Duration.Cut.Poly I) : 0 ≤ level u v J i j G f q := by
  have hm := moment_nonneg (stretch (graph u v J hJ) q) h (continuous_dilate (q := q) hG)
    (fun τ => h₀ (dilate i j q τ)) (dye q f)
  rw [moment_eq h hJ hq] at hm
  exact nonneg_of_mul_nonneg_left hm (LeeYang.partition_pos
    (continuous_exchange (u := u) (v := v) (J := dim u v J q) N))

/-- The mean times the vacuum is a mixture of planar tables. -/
theorem level_vacancy (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hG : Continuous G)
    (h₀ : 0 ≤ G) (f : Duration.Cut.Poly I) :
    ENNReal.ofReal (level u v J i j G f q) * vacancy (graph u v J hJ) i j q =
      blend (flat I i j) (tilt (graph u v J hJ) G) (Duration.Cut.value (graph u v J hJ) f) q := by
  have hq₀ : 0 ≤ q := fun x => (hq x).le
  refine (ENNReal.mul_right_inj (factor_ne_zero i j hq) (factor_ne_top i j q)).mp ?_
  rw [mul_left_comm, moment_vacancy h hJ hq, factor_blend h _ hq hG h₀, moment_eq h hJ hq₀,
    ENNReal.ofReal_mul (level_nonneg h hJ hq₀ hG h₀ f)]

variable (g : Bridge.Graph I E)

omit [Fintype I] in
theorem planar_swap (w : I → ℂ) (f : Duration.Cut.Poly I) :
    planar w (rename Sum.swap f) = conj (planar w f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.rename_C, planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact (Complex.conj_ofReal _).symm
  | add f h hf hh => simp only [map_add, hf, hh]
  | mul_X f x hf =>
    rw [map_mul, map_mul, map_mul, map_mul, hf]
    rcases x with x | x <;> simp [planar]

/-- A table does not change when all signs are exchanged. -/
theorem value_swap (f : Duration.Cut.Poly I) :
    Duration.Cut.value g (rename Sum.swap f) = Duration.Cut.value g f := by
  funext q
  refine (ENNReal.toReal_eq_toReal_iff' (value_ne_top _ _ _) (value_ne_top _ _ _)).mp ?_
  rw [← integral_planar, ← integral_planar]
  simp only [planar_swap, Complex.conj_re]

variable [DecidableEq I]

/-- The rule for a positive label. -/
theorem blend_left (hG : Continuous G) (q : I → ℝ) (x : I) (f : Duration.Cut.Poly I) :
    blend (flat I i j) (tilt g G) (Duration.Cut.value g (X (Sum.inl x) * f)) q =
      ∑ b, act (mix g (Pi.single x 1) (Pi.single b 1))
        (blend (flat I i j) (tilt g G) (Duration.Cut.value g (pderiv (Sum.inr b) f))) q := by
  have hm (b : I) := measurable_act (Bridge.Chain.bare g x b)
    (measurable_value g (pderiv (Sum.inr b) f))
  have hs : blend (flat I i j) (tilt g G) (Duration.Cut.value g (X (Sum.inl x) * f)) q =
      blend (flat I i j) (tilt g G) (fun r => ∑' b, act (Bridge.Chain.bare g x b)
        (Duration.Cut.value g (pderiv (Sum.inr b) f)) r) q :=
    blend_congr _ fun s hs _ => by rw [pull g hs, tsum_fintype]
  rw [hs, blend_tsum _ (measurable_tilt g hG) hm, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [single_pair, act_blend _ _ (measurable_tilt g hG) (measurable_value g _)]

/-- The rule for a negative label. -/
theorem blend_right (hG : Continuous G) (q : I → ℝ) (x : I) (f : Duration.Cut.Poly I) :
    blend (flat I i j) (tilt g G) (Duration.Cut.value g (X (Sum.inr x) * f)) q =
      ∑ b, act (mix g (Pi.single x 1) (Pi.single b 1))
        (blend (flat I i j) (tilt g G) (Duration.Cut.value g (pderiv (Sum.inl b) f))) q := by
  have h := blend_left (i := i) (j := j) (G := G) g hG q x (rename Sum.swap f)
  have hx : (X (Sum.inl x) * rename Sum.swap f : Duration.Cut.Poly I) =
      rename Sum.swap (X (Sum.inr x) * f) := by simp
  have hd (b : I) : pderiv (Sum.inr b) (rename Sum.swap f) =
      rename Sum.swap (pderiv (Sum.inl b) f) :=
    MvPolynomial.pderiv_rename (f := Sum.swap) Sum.swap_leftInverse.injective (Sum.inl b) f
  simpa only [hx, hd, value_swap] using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
