module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Average
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A canonical annular sector around the meeting point. Vary both
the inner and the outer radius while keeping the curvature free.
The moving circle is strictly ordered outside the deleted disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Real Set Metric MeasureTheory
open Strong.Opening (Nested)
open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {p u R t g : ℝ}

def trace (p u : ℝ) (z : ℂ) := (4-p^2)*z.im + 2*u*‖z‖^2
def model (p u R t : ℝ) := {z : ℂ | ‖z‖ < R ∧ t < ‖z‖ ∧ trace p u z < 0}

theorem trace_continuous (p u : ℝ) : Continuous (trace p u) := by unfold trace; fun_prop

theorem model_open (p u R t : ℝ) : IsOpen (model p u R t) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt (trace_continuous p u) continuous_const))

theorem model_bounded (p u R t : ℝ) : Bornology.IsBounded (model p u R t) :=
  isBounded_iff_forall_norm_le.mpr ⟨R,fun _ h => h.1.le⟩

theorem model_point (hp : p ∈ small) (hu : u ≤ 12) (hR : p/16 ≤ R) (ht : t < p/32) :
    (model p u R t).Nonempty := by
  let z := -(p/32) • Complex.I
  have h := hp.1
  have hn : ‖z‖ = p/32 := by
    rw [show z = -(p/32) • Complex.I from rfl,norm_smul,Complex.norm_I,mul_one,
      Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0 < p/32)]
  have hi : z.im = -(p/32) := by unfold z; rw [Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
  refine ⟨z,?_⟩
  change ‖z‖ < R ∧ t < ‖z‖ ∧ trace p u z < 0
  rw [trace,hn,hi]
  refine ⟨by linarith only [hR,h],ht,?_⟩
  have hh : 3 ≤ 4-p^2 := by linarith only [pow_le_pow_left₀ h.le (short hp) 2]
  linarith only [h,mul_le_mul_of_nonneg_right hu (sq_nonneg (p/32)),
    mul_le_mul_of_nonneg_right hh h.le,mul_le_mul_of_nonneg_right (short hp) h.le]

theorem model_nested (hp : p ∈ small) (hg : g ∈ Ioo 0 (p/128)) :
    Nested (Ioo 0 1) (-12) 12
      (fun s v => model p (-v) ((1+s)*p/16) ((2-s)*g)) where
  bounded _ _ _ _ := model_bounded _ _ _ _
  opened _ _ _ _ := model_open _ _ _ _
  point _ hs _ hv := model_point hp (by linarith only [hv.1])
    (by linarith only [mul_pos hs.1 hp.1])
    (by linarith only [hg.2,mul_pos hs.1 hg.1,hp.1])
  mono _ _ := by
    rintro _ _ _ _ huv z ⟨hz,ht,hi⟩
    refine ⟨hz,ht,?_⟩
    unfold trace at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_right huv (sq_nonneg ‖z‖)]
  inside r hr s _ hrs u _ v _ huv z hz := by
    have h : closure (model p (-u) ((1+r)*p/16) ((2-r)*g)) ⊆
        {z : ℂ | ‖z‖ ≤ (1+r)*p/16} ∩
          ({z : ℂ | (2-r)*g ≤ ‖z‖} ∩ {z : ℂ | trace p (-u) z ≤ 0}) :=
      closure_minimal (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩)
        ((isClosed_le continuous_norm continuous_const).inter
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le (trace_continuous p (-u)) continuous_const)))
    have hm := h hz
    have ha : ‖z‖ ≤ (1+r)*p/16 := hm.1
    have hb : (2-r)*g ≤ ‖z‖ := hm.2.1
    have hc : trace p (-u) z ≤ 0 := hm.2.2
    have hp' := (mul_pos (by linarith only [hr.2] : 0 < 2-r) hg.1).trans_le hb
    refine ⟨by linarith only [ha,mul_lt_mul_of_pos_right hrs hp.1],
      by linarith only [hb,mul_lt_mul_of_pos_right hrs hg.1],?_⟩
    unfold trace at hc ⊢
    linarith only [hc,mul_lt_mul_of_pos_right huv (sq_pos_of_pos hp')]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem model_dual (q : Lower.Source G τ V) (hp : p ∈ small) (hg : g ∈ Ioo 0 (p/128)) :
    ∃ R ∈ Ioo (p/16) (p/8), ∃ t ∈ Ioo g (2*g),
      ∀ᵐ u : ℝ, u ∈ Hinge.zone → DualAt (planeNet G.net) (model p u R t) := by
  obtain ⟨s,hs,he⟩ : ∃ s ∈ Ioo (0:ℝ) 1,
      {v ∈ Ioo (-12:ℝ) 12 | ¬ DualAt (planeNet G.net)
        (model p (-v) ((1+s)*p/16) ((2-s)*g))}.Countable := by
    by_contra h
    have hh : (Ioo (0:ℝ) 1).Countable := by
      refine ((model_nested hp hg).exception q).mono ?_
      exact fun s hs => ⟨hs,fun he => h ⟨s,hs,he⟩⟩
    have hz := hh.measure_zero volume
    rw [Real.volume_Ioo] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr zero_lt_one)).ne' hz
  refine ⟨(1+s)*p/16,?_,(2-s)*g,?_,?_⟩
  · constructor <;> linarith only [mul_pos hs.1 hp.1,mul_lt_mul_of_pos_right hs.2 hp.1]
  · constructor <;> linarith only [mul_pos hs.1 hg.1,mul_lt_mul_of_pos_right hs.2 hg.1]
  rw [ae_iff]
  refine ((he.image Neg.neg).mono ?_).measure_zero volume
  intro u hu
  simp only [mem_ofPred_eq,not_forall,exists_prop] at hu
  have hv : -u ∈ Ioo (-12:ℝ) 12 := by constructor <;> linarith only [hu.1.1,hu.1.2]
  exact ⟨-u,⟨hv,by simpa only [neg_neg] using hu.2⟩,neg_neg _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
