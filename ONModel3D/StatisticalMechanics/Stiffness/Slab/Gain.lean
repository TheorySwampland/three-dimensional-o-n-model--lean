module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Factor
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Value
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus

/-! The pressure increase of a periodic prism under a constant imaginary rotation.
The cutting planes are fixed by the source comparison, and the slabs between
them are bounded by their curvature. The kernels of the slabs are bounded by
the kernel of the prism in the homogeneous field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter (poleSpin)
open FixedCenter.Large (twist uniform prismMap torusGain)

variable {k n M : ℕ} [NeZero M] [NeZero (k*(n+1))] {N : ℕ+} {i j : Fin N} {β h : ℝ}


/-- The partition function of one slab at the angle `z`. -/
def slabValue (i j : Fin N) (β h : ℝ) (n M : ℕ) [NeZero M] (z : ℂ) : ℂ :=
  legValue i j (Prod.fst : Layers n M × Fin 3 → Layers n M) head (bond β) Prod.snd
    (endStrength height n β h) (endAngle height n) z

/-- The integral over the prism with fixed planes. -/
theorem integral_pinned (hn : 1 ≤ n) (hij : i ≠ j) (t : ℝ) :
    (∫ ζ, Complex.exp (prismExponent i j β h t (k*(n+1)) M (pinned (cells k n M) i ζ))
      ∂prior (Fin k × Layers n M) N) =
        (Real.exp (Fintype.card (Fin k × Plate M) * (2 * β + h)) : ℂ) *
          slabValue i j β h n M (t * Complex.I) ^ k := by
  have h1 (ζ : Fin k × Layers n M → Spin N) :
      Complex.exp (prismExponent i j β h t (k*(n+1)) M (pinned (cells k n M) i ζ)) =
        (Real.exp (Fintype.card (Fin k × Plate M) * (2 * β + h)) : ℂ) *
          ∏ s, Complex.exp (slabExponent i j β h t n M fun x => ζ (s,x)) := by
    rw [pinned_exponent hn hij, add_comm, Complex.exp_add, Complex.exp_sum, Complex.ofReal_exp]
  simp only [h1, integral_const_mul]
  refine congrArg _ ((integral_copies fun _ η =>
    Complex.exp (slabExponent (N := N) i j β h t n M η)).trans ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine congrArg (· ^ k) ?_
  have h2 := legValue_gauge (N := N) (u := (Prod.fst : Layers n M × Fin 3 → Layers n M))
    (v := head) (J := bond β) (κ := Prod.snd) (g := endStrength height n β h)
    (d := endAngle height n) hij (fun x => (height x : ℝ)) 0 (t * Complex.I)
  rw [zero_add] at h2
  exact h2.symm

theorem norm_slabValue_zero : slabValue (N := N) i j β h n M 0 =
    (‖slabValue (N := N) i j β h n M 0‖ : ℂ) ∧ 0 < ‖slabValue (N := N) i j β h n M 0‖ := by
  have h1 : slabValue (N := N) i j β h n M 0 =
      (partition (act (N := N) i (Prod.fst : Layers n M × Fin 3 → Layers n M) head (bond β)
        (legTotal Prod.snd (endStrength height n β h))) : ℂ) := legValue_zero
  have h2 := LeeYang.partition_pos (continuous_act (N := N) i
    (Prod.fst : Layers n M × Fin 3 → Layers n M) head (bond β)
      (legTotal Prod.snd (endStrength height n β h)))
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
  exact ⟨rfl, h2⟩

/-- The relative weight with fixed planes. -/
theorem pinned_twist_le (hn : 1 ≤ n) (hij : i ≠ j) {t B : ℝ}
    (hB : ‖slabValue (N := N) i j β h n M (t * Complex.I)‖ ≤
      Real.exp B * ‖slabValue (N := N) i j β h n M 0‖) :
    pinnedMean (cells k n M) i (act i Prod.fst (FixedCenter.Large.target (prismMap (k*(n+1)) M))
        (fun _ => β) (fun _ => h)) (fun σ => (Complex.exp (twist Prod.fst
          (FixedCenter.Large.target (prismMap (k*(n+1)) M)) (fun _ => β) i j
            (fun e => t * uniform e) σ)).re) ≤ Real.exp (k * B) := by
  let H := act (N := N) i Prod.fst (FixedCenter.Large.target (prismMap (k*(n+1)) M))
    (fun _ => β) (fun _ => h)
  let c := Real.exp (Fintype.card (Fin k × Plate M) * (2 * β + h))
  obtain ⟨hV, hV0⟩ := norm_slabValue_zero (N := N) (i := i) (j := j) (β := β) (h := h) (n := n) (M := M)
  have hc : 0 < c := Real.exp_pos _
  have hcont (t : ℝ) : Continuous fun ζ : Fin k × Layers n M → Spin N =>
      Complex.exp (prismExponent i j β h t (k*(n+1)) M (pinned (cells k n M) i ζ)) := by
    have h1 : Continuous fun σ : ZMod (k*(n+1)) × Plate M → Spin N =>
        prismExponent i j β h t (k*(n+1)) M σ :=
      (FixedCenter.Large.Plane.continuous_twist _).add
        (Complex.continuous_ofReal.comp (continuous_act _ _ _ _ _))
    exact (h1.comp ((continuous_joinSpins (cells k n M)).comp
      (continuous_const.prodMk continuous_id))).cexp
  have hnum : (∫ ζ, (Complex.exp (twist Prod.fst (FixedCenter.Large.target (prismMap (k*(n+1)) M))
      (fun _ => β) i j (fun e => t * uniform e) (pinned (cells k n M) i ζ))).re *
        Real.exp (H (pinned (cells k n M) i ζ)) ∂prior (Fin k × Layers n M) N) =
          ((c : ℂ) * slabValue (N := N) i j β h n M (t * Complex.I) ^ k).re := by
    rw [← integral_pinned hn hij t]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ζ => ?_)) (integral_re
      ((hcont t).integrable_of_hasCompactSupport (.of_compactSpace _)))
    dsimp only
    rw [prismExponent, Complex.exp_add, ← Complex.ofReal_exp]
    exact (Complex.re_mul_ofReal _ _).symm
  have hden : (∫ ζ, Real.exp (H (pinned (cells k n M) i ζ)) ∂prior (Fin k × Layers n M) N) =
      c * ‖slabValue (N := N) i j β h n M 0‖ ^ k := by
    have h1 := integral_pinned (k := k) (M := M) (β := β) (h := h) hn hij (N := N) 0
    simp only [prismExponent_zero, Complex.ofReal_zero, zero_mul] at h1
    rw [hV] at h1
    have h2 : (∫ ζ, Complex.exp ((H (pinned (cells k n M) i ζ) : ℝ) : ℂ)
        ∂prior (Fin k × Layers n M) N) =
          ((∫ ζ, Real.exp (H (pinned (cells k n M) i ζ)) ∂prior (Fin k × Layers n M) N : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [Complex.ofReal_exp]
    rw [h2] at h1
    exact_mod_cast h1
  change _ / _ ≤ _
  rw [hnum, hden, div_le_iff₀ (mul_pos hc (pow_pos hV0 k))]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB k) hc.le).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  ring

/-- The pressure increase of the prism at zero field. -/
theorem torusGain_le (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hn : 1 ≤ n) {t B : ℝ} (hB : ‖slabValue (N := N) i j β h n M (t * Complex.I)‖ ≤
      Real.exp B * ‖slabValue (N := N) i j β h n M 0‖) :
    torusGain (N := N) β (prismMap (k*(n+1)) M) i j (fun e => t * uniform e) ≤ k * B := by
  let v := FixedCenter.Large.target (prismMap (k*(n+1)) M)
  let H := FixedCenter.Large.action (N := N) β (prismMap (k*(n+1)) M)
  have hH : H = act i Prod.fst v (fun _ => β) (fun _ => 0) := by
    funext σ
    rw [show H = LayerBridge.Capacity.exchange Prod.fst v (fun _ => β) from
      FixedCenter.Large.Plane.action_eq β _]
    simp [act, projection]
  have hr : FixedCenter.Large.ratio Prod.fst v (fun _ => β) i j H (fun e => t * uniform e) =
      mean (act i Prod.fst v (fun _ => β) (fun _ => 0)) (fun σ => (Complex.exp (twist Prod.fst v
        (fun _ => β) i j (fun e => t * uniform e) σ)).re) := by
    rw [← hH, FixedCenter.Large.ratio, mean]
    refine congrArg (· / _) ?_
    have hc : Continuous fun σ : ZMod (k*(n+1)) × Plate M → Spin N =>
        Complex.exp (twist Prod.fst v (fun _ => β) i j (fun e => t * uniform e) σ) *
          (Real.exp (H σ) : ℂ) := by
      rw [hH]
      exact (FixedCenter.Large.Plane.continuous_twist _).cexp.mul
        (Complex.continuous_ofReal.comp (continuous_act _ _ _ _ _).rexp)
    refine (integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans
      (integral_congr_ae (ae_of_all _ fun σ => ?_))
    exact Complex.re_mul_ofReal _ _
  have h1 := (mean_twist_mono (u := Prod.fst) (v := v) (J := fun _ => β) (h := fun _ => 0)
    (h' := fun _ => h) h3 h4 hij (fun _ => hβ) (fun _ => le_rfl) (fun _ => hh)
      (fun e => t * uniform e)).trans ((twist_le_pinned h3 h4 hij (fun _ => hβ) (fun _ => hh)
        (cells k n M) fun e => t * uniform e).trans (pinned_twist_le hn hij hB))
  rw [← hr] at h1
  have h0 : 0 < FixedCenter.Large.ratio Prod.fst v (fun _ => β) i j H (fun e => t * uniform e) := by
    have hle := FixedCenter.Large.Plane.one_le_ratio (u := Prod.fst) (v := v) (J := fun _ => β) hij
      (fun _ => hβ) (FixedCenter.Large.Plane.visible_zero (I := ZMod (k*(n+1)) × Plate M) hij)
        continuous_const (fun e => t * uniform e)
    rw [FixedCenter.Large.Plane.energy_exchange, ← FixedCenter.Large.Plane.action_eq β] at hle
    exact zero_lt_one.trans_le hle
  refine (Real.log_le_log h0 h1).trans_eq ?_
  exact Real.log_exp _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
