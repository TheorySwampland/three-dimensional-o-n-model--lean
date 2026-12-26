module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Surface
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Box

/-! Signed directions and the Euclidean scales of the coarse and fine readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Table.Moment

variable {Ω : Type} [MeasurableSpace Ω]

/-- An exponential moment on the indicated scale. -/
structure Light (μ : Measure Ω) (F : Ω → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  bounded : Bounded F
  exp : (∫ σ, Real.exp (|F σ| / s) ∂μ) ≤ 4

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {β η C A ε b : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- An arbitrary signed direction, on any finite subset of one translated
front box. The scale is proportional to its Euclidean length. -/
def Directions (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (C : ℝ) : Prop :=
  ∀ (p : ℤ) (S : Finset Site), S ⊆ front₀ p 0 R R →
    ∀ (v : Site → ℝ) (t : ℝ), 0 < t → ∑ x ∈ S, v x ^ 2 ≤ t ^ 2 →
      Light ν.toMeasure (fun σ => ∑ x ∈ S, v x * signalAt i j ν R x σ) (C*t)

theorem directions (h : Setting β ν i j) (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C > (0:ℝ), Late i j ν η C₀ fun R => Directions i j ν R C := by
  obtain ⟨D, hD, R₀, hh⟩ := Terminal.form_box h hη hη' C₀
  refine ⟨32 * √(6*D), by positivity, R₀, fun R hR hrec p S hS v t ht hv => ?_⟩
  obtain ⟨hR, hY, hf⟩ := hh R hR hrec
  let Y := unit i j ν R
  have hY₀ : 0 < Y := by unfold Y; linarith
  have h₁ : 1 / (R:ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hR)).mpr (cast_one hR)
  let u (x : ↥S) := v x / √Y
  have hrel (x y : ↥S) (_ : |u x| ≠ 0) (_ : |u y| ≠ 0) :
      |(y.val 0:ℝ) - x.val 0| ≤ 1 * R := by
    have hx := mem_front₀.mp (hS x.property)
    have hy := mem_front₀.mp (hS y.property)
    rw [one_mul]
    exact_mod_cast (show |y.val 0 - x.val 0| ≤ (R:ℤ) by rw [abs_le]; omega)
  have hg := hf p S hS 1 h₁ le_rfl (fun x => |u x|) hrel
  have he : ∑ x : ↥S, |u x| ^ 2 ≤ t ^ 2 / Y := by
    simp only [u, sq_abs, div_pow, Real.sq_sqrt hY₀.le]
    rw [← sum_div, sum_coe_sort S (fun x => v x ^ 2)]
    exact div_le_div_of_nonneg_right hv hY₀.le
  have hform : Screen.form ν i j S (fun x => |u x|) ≤ D*t^2 := by
    rw [Real.one_rpow, mul_one] at hg
    refine hg.trans ((mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ D*Y)).trans_eq ?_)
    field_simp
  have ht' := Screen.exp_signed h (v := u) (by positivity) hform
  have he' (σ : SpinConfiguration N) :
      (∑ x ∈ S, v x * signalAt i j ν R x σ) = ∑ x, u x * signal i j S x σ := by
    rw [← sum_coe_sort S]
    exact sum_congr rfl fun x _ => by unfold signalAt u signal Y; ring
  refine ⟨by positivity, Bounded.sum _ (fun x => (signal_bound i j ν R x).const_mul _), ?_⟩
  rw [← mul_assoc (6:ℝ), Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, ← mul_assoc] at ht'
  simp_rw [he']
  exact ht'

theorem Basis.light (P : Basis M k b) (h : Directions i j ν R C) (a : P.Index) :
    Light ν.toMeasure (P.reading (signalAt i j ν R) a) C := by
  unfold reading
  simpa only [mul_one] using
    h p M.whole M.whole_range (P.vec a) 1 one_pos
      ((P.coordinates.unit a).le.trans (by norm_num))

theorem Basis.light_forward (P : Basis M k b) (h : Directions i j ν R C) (a : P.Index) :
    Light ν.toMeasure (P.forward (signalAt i j ν R) a) C := by
  rw [forward]
  split
  · exact ⟨(P.light h a).pos, .const _, by simp⟩
  · exact P.light h a

namespace Band

variable {T : Finset (Fin f)} {l : Fin f → Fin M.B} (D : Band M k b T l)

/-- Cost of a row on this frequency band. -/
def weight (C : ℝ) (e : Fin f) := C * (9*b / √((D.d e:ℝ)^3))

def field (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (y : M.Position T l) (e : Fin f) (σ : SpinConfiguration N) :=
  ∑ x ∈ cell (origin p) (D.d e) (y.val e), D.H e (y.val e) x * signalAt i j ν R x σ

theorem row_light (hb : 1 ≤ b) (h : Directions i j ν R C) (y : M.Position T l) (e : Fin f) :
    Light ν.toMeasure (D.field i j ν y e) (D.weight C e) := by
  have hd : (0:ℝ) < D.d e := Nat.cast_pos.mpr (D.positive e)
  have hb' := zero_lt_one.trans_le hb
  refine h p _ ?_ _ _ (by positivity) ?_
  · intro x hx
    have h₁ := M.region_range T l e (D.full e _ (Fintype.mem_piFinset.mp y.property e) hx)
    rw [mem_front₀] at h₁ ⊢
    omega
  · refine (sum_le_card_nsmul _ _ ((9*b/(D.d e:ℝ)^3)^2) (fun x _ =>
      sq_le_sq.mpr ((D.estimate e _ _).trans (le_abs_self _)))).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_cell_le (origin p) (D.d e) (y.val e)))
      (sq_nonneg _)).trans_eq ?_
    rw [Nat.cast_pow, div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
