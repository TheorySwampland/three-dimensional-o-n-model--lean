module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Insert
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Link

/-! Unnormalized moments of two smeared components in an exponential source, as
products of chains applied to the weight. Every product of two directions is
bilinear, so null directions have no chains among themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open Length (pole)
open LeeYang (prior)
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+}

/-- The bilinear product of two directions. -/
def dot (u v : Fin N → ℂ) : ℂ := ∑ c, u c * v c

/-- The component in the direction `w`, smeared with the window `φ`. -/
def lin (φ : I → ℝ) (w : Fin N → ℂ) (ξ : Field I N) : ℂ := ∑ a, ∑ c, (φ a : ℂ) * w c * (ξ a c : ℂ)

theorem lin_eq_clm (φ : I → ℝ) (w : Fin N → ℂ) : lin (N := N) φ w =
    ⇑(∑ a, ∑ c, ((φ a : ℂ) * w c) • (Complex.ofRealCLM.comp ((EuclideanSpace.proj c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) a)))) := by
  funext ξ
  simp only [lin, sum_apply, smul_apply, smul_eq_mul]
  rfl

theorem contDiff_lin (φ : I → ℝ) (w : Fin N → ℂ) : ContDiff ℝ 1 (lin (N := N) φ w) := by
  rw [lin_eq_clm]
  exact ContinuousLinearMap.contDiff _

/-- The product of two powers in an exponential source. -/
def mono (φ ψ f : I → ℝ) (u v H : Fin N → ℂ) (k l : ℕ) (ξ : Field I N) : ℂ :=
  lin φ u ξ ^ k * lin ψ v ξ ^ l * Complex.exp (lin f H ξ)

variable (g : Bridge.Graph I E) (φ ψ f : I → ℝ) (u v H : Fin N → ℂ) (k l : ℕ)

theorem contDiff_mono : ContDiff ℝ 1 (mono φ ψ f u v H k l) :=
  (((contDiff_lin φ u).pow k).mul ((contDiff_lin ψ v).pow l)).mul (contDiff_lin f H).cexp

theorem mono_swap : mono ψ φ f v u H l k = mono φ ψ f u v H k l :=
  funext fun ξ => by rw [mono, mono, mul_comm (lin ψ v ξ ^ l)]

section Value

variable {G G' : Field I N → ℂ}

theorem integrable_value (hG : Continuous G) (q : I → ℝ) : Integrable
    (fun σ : I → Spin N => G (spread' q σ) * Complex.exp (action g (spread' q σ))) (prior I N) := by
  have hs : Continuous fun σ : I → Spin N => spread' q σ :=
    continuous_spread.comp (continuous_const.prodMk continuous_id)
  exact ((hG.comp hs).mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
    ((contDiff_action g).continuous.comp hs)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem value_smul (c : ℂ) (G : Field I N → ℂ) (q : I → ℝ) :
    value g (fun ξ => c * G ξ) q = c * value g G q := by
  simp only [value, mul_assoc, integral_const_mul]
  ring

theorem value_sum {ι : Type*} (s : Finset ι) {G : ι → Field I N → ℂ} (hG : ∀ i, Continuous (G i))
    (q : I → ℝ) : value g (fun ξ => ∑ i ∈ s, G i ξ) q = ∑ i ∈ s, value g (G i) q := by
  simp only [value, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_value g (hG i) q, Finset.mul_sum]

theorem value_add (hG : Continuous G) (hG' : Continuous G') (q : I → ℝ) :
    value g (fun ξ => G ξ + G' ξ) q = value g G q + value g G' q := by
  simp only [value, add_mul]
  rw [integral_add (integrable_value g hG q) (integrable_value g hG' q), mul_add]

end Value

variable [DecidableEq I]

omit [Fintype E] in
theorem fderiv_lin (φ : I → ℝ) (w : Fin N → ℂ) (b : I) (c : Fin N) (ξ : Field I N) :
    fderiv ℝ (lin φ w) ξ (Pi.single b (pole c)) = φ b * w c := by
  rw [lin_eq_clm, ContinuousLinearMap.fderiv, ← lin_eq_clm, lin, Finset.sum_eq_single_of_mem b
    (Finset.mem_univ b), Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · simp [pole]
  · intro d _ hd
    simp [pole, hd]
  · intro a _ ha
    simp [ha]

omit [Fintype E] in
theorem slot_mono (b : I) (c : Fin N) (ξ : Field I N) :
    slot (mono φ ψ f u v H k l) b c ξ =
      (k * (φ b * u c)) * mono φ ψ f u v H (k - 1) l ξ +
        (l * (ψ b * v c)) * mono φ ψ f u v H k (l - 1) ξ +
        (f b * H c) * mono φ ψ f u v H k l ξ := by
  have h1 := (((contDiff_lin φ u).differentiable one_ne_zero) ξ).hasFDerivAt.pow k
  have h2 := (((contDiff_lin ψ v).differentiable one_ne_zero) ξ).hasFDerivAt.pow l
  have h3 := (((contDiff_lin f H).differentiable one_ne_zero) ξ).hasFDerivAt.cexp
  have h : HasFDerivAt (mono φ ψ f u v H k l) _ ξ := (h1.mul h2).mul h3
  rw [slot, h.fderiv]
  simp only [add_apply, smul_apply, fderiv_lin, smul_eq_mul, mono, nsmul_eq_mul, Pi.mul_apply]
  ring

/-- The unnormalized moment as a table. -/
def state (hN : 2 ≤ N.val) : Table I :=
  tab (value g (mono φ ψ f u v H k l)) (good_value hN g (contDiff_mono φ ψ f u v H k l).continuous)

/-- One more factor in the direction `u`. -/
theorem state_succ (hN : 2 ≤ N.val) : state g φ ψ f u v H (k + 1) l hN =
    (1 / 2 * k * dot u u) • (link g φ φ).val (state g φ ψ f u v H (k - 1) l hN) +
      (1 / 2 * l * dot u v) • (link g φ ψ).val (state g φ ψ f u v H k (l - 1) hN) +
      (1 / 2 * dot u H) • (link g φ f).val (state g φ ψ f u v H k l hN) := by
  refine ext_inside fun q hq => ?_
  have hc (k l : ℕ) := (contDiff_mono φ ψ f u v H k l).continuous
  have hg (k l : ℕ) : Good (value g (mono φ ψ f u v H k l)) := good_value hN g (hc k l)
  have hco (a : I) (c : Fin N) : Continuous fun ξ : Field I N => ((ξ a c : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp
      (continuous_apply a))
  have e1 : mono φ ψ f u v H (k + 1) l = fun ξ => ∑ a, ∑ c, ((φ a : ℂ) * u c) *
      ((ξ a c : ℂ) * mono φ ψ f u v H k l ξ) := by
    funext ξ
    rw [mono, pow_succ', mul_assoc (lin φ u ξ), mul_assoc (lin φ u ξ)]
    change lin φ u ξ * mono φ ψ f u v H k l ξ = _
    simp only [lin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have hcc (z : ℂ) (k l : ℕ) : Continuous fun ξ : Field I N => z * mono φ ψ f u v H k l ξ :=
    continuous_const.mul (hc k l)
  have hcc2 (z w : ℂ) : Continuous fun ξ : Field I N =>
      z * mono φ ψ f u v H k (l - 1) ξ + w * mono φ ψ f u v H k l ξ := (hcc z _ _).add (hcc w _ _)
  have hma (a : I) (c : Fin N) : Continuous fun ξ : Field I N => ((φ a : ℂ) * u c) *
      ((ξ a c : ℂ) * mono φ ψ f u v H k l ξ) := continuous_const.mul ((hco a c).mul (hc k l))
  have hms (a : I) : Continuous fun ξ : Field I N => ∑ c, ((φ a : ℂ) * u c) *
      ((ξ a c : ℂ) * mono φ ψ f u v H k l ξ) := continuous_finsetSum _ fun c _ => hma a c
  have hs (b : I) (c : Fin N) (r : I → ℝ) :
      value g (fun ξ => 1 / 2 * slot (mono φ ψ f u v H k l) b c ξ) r =
        (1 / 2 * (k * (φ b * u c))) * value g (mono φ ψ f u v H (k - 1) l) r +
          ((1 / 2 * (l * (ψ b * v c))) * value g (mono φ ψ f u v H k (l - 1)) r +
            (1 / 2 * (f b * H c)) * value g (mono φ ψ f u v H k l) r) := by
    rw [← value_smul, ← value_smul, ← value_smul,
      ← value_add g (hcc _ k (l - 1)) (hcc _ k l),
      ← value_add g (hcc _ (k - 1) l) (hcc2 _ _)]
    refine congrArg (fun G => value g G r) (funext fun ξ => ?_)
    rw [slot_mono]
    ring
  have hT (k l : ℕ) (a b : I) : carry g a b (state g φ ψ f u v H k l hN).val q =
      carry g a b (value g (mono φ ψ f u v H k l)) q :=
    carry_congr g a b (fun r hr => tab_apply _ hr) q
  have hl : (state g φ ψ f u v H (k + 1) l hN).val q = ∑ a, ∑ c, ((φ a : ℂ) * u c) *
      ∑ b, ((1 / 2 * (k * (φ b * u c))) * carry g a b (value g (mono φ ψ f u v H (k - 1) l)) q +
        ((1 / 2 * (l * (ψ b * v c))) * carry g a b (value g (mono φ ψ f u v H k (l - 1))) q +
          (1 / 2 * (f b * H c)) * carry g a b (value g (mono φ ψ f u v H k l)) q)) := by
    rw [state, tab_apply _ hq, e1, value_sum g _ hms]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [value_sum g _ (hma a)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [value_smul, insert_eq hN g (contDiff_mono φ ψ f u v H k l) a c hq]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    rw [funext (hs b c), carry_add g a b ((hg _ _).smul _) (((hg _ _).smul _).add ((hg _ _).smul _)),
      carry_add g a b ((hg _ _).smul _) ((hg _ _).smul _), carry_smul, carry_smul, carry_smul]
  change _ = (1 / 2 * k * dot u u) * ((link g φ φ).val (state g φ ψ f u v H (k - 1) l hN)).val q +
      (1 / 2 * l * dot u v) * ((link g φ ψ).val (state g φ ψ f u v H k (l - 1) hN)).val q +
      (1 / 2 * dot u H) * ((link g φ f).val (state g φ ψ f u v H k l hN)).val q
  rw [hl, link_apply, link_apply, link_apply]
  simp only [hT, dot, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  · exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
