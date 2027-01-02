module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Hilbert
import Mathlib.Tactic.Positivity

/-! All positive powers of a fixed exterior probe product are square integrable.
The estimate below keeps a precise fourth-moment cost on the moving factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open MeasureTheory Filter
open Meet.Marker (Second)
open Meet.Calibration (second_of_norm square_eq pairing enlarge)
open scoped Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h q u : Ω → ℝ}
    {a b c C T : ℝ} {k : ℕ}

def Powers (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∀ k : ℕ, MemLp (f^k) 2 μ

theorem Powers.mem (h : Powers μ f) : MemLp f 2 μ := by
  simpa only [pow_one] using h.2 1

theorem second_self (h : MemLp f 2 μ) : Second μ f ‖h.toLp f‖ :=
  second_of_norm h le_rfl

theorem second_mono {F : Ω → ℝ} (h : Second μ f a) (hF : Measurable F)
    (hm : ∀ ω, |F ω| ≤ |f ω|) : Second μ F a := by
  have hv := h.1.mono hF.aestronglyMeasurable (.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using hm ω)
  refine ⟨hv,(integral_mono hv.integrable_sq h.1.integrable_sq ?_).trans h.2⟩
  intro ω
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hm ω) 2

theorem product_mem (hf : Measurable f) (hg : Measurable g)
    (h₁ : MemLp (f^2) 2 μ) (h₂ : MemLp (g^2) 2 μ) : MemLp (f*g) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hf.mul hg).aestronglyMeasurable).mpr
  have hm : Integrable (fun ω => (f ω)^2 * (g ω)^2) μ := h₁.integrable_mul h₂
  simpa only [Pi.mul_apply,mul_pow] using hm

theorem product_second (hf : Measurable f) (hg : Measurable g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : Second μ (f^2) a) (h₂ : Second μ (g^2) b) :
    Second μ (f*g) (Real.sqrt (a*b)) := by
  refine ⟨product_mem hf hg h₁.1 h₂.1,?_⟩
  rw [Real.sq_sqrt (mul_nonneg ha hb)]
  simpa only [Pi.pow_apply,Pi.mul_apply,mul_pow] using
    (le_abs_self _).trans (pairing h₁ h₂ ha hb)

theorem Powers.mul (hf : Powers μ f) (hg : Powers μ g) : Powers μ (f*g) := by
  refine ⟨hf.1.mul hg.1,fun n => ?_⟩
  rw [mul_pow]
  refine product_mem (hf.1.pow_const n) (hg.1.pow_const n) ?_ ?_
  · rw [← pow_mul]
    exact hf.2 _
  rw [← pow_mul]
  exact hg.2 _

theorem Powers.power (hf : Powers μ f) (k : ℕ) : Powers μ (f^k) := by
  refine ⟨hf.1.pow_const k,fun n => ?_⟩
  rw [← pow_mul]
  exact hf.2 _

theorem Powers.scale (hf : Powers μ f) (a : ℝ) : Powers μ (a • f) := by
  refine ⟨measurable_const.mul hf.1,fun n => ?_⟩
  have he : (a • f)^n = (a^n) • f^n := by
    funext x
    simp only [Pi.pow_apply,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [he]
  exact (hf.2 n).const_smul _

theorem Powers.prod [IsFiniteMeasure μ] {I : Type} {S : Finset I} {U : I → Ω → ℝ}
    (h : ∀ i ∈ S, Powers μ (U i)) : Powers μ (Meet.Marker.word S U) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show Meet.Marker.word ∅ U = 1 from funext fun _ => Finset.prod_empty]
    refine ⟨measurable_const,fun n => ?_⟩
    change MemLp ((1 : Ω → ℝ)^n) 2 μ
    rw [one_pow]
    exact memLp_const _
  | @insert i S hi ih =>
    have he := (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [show Meet.Marker.word (insert i S) U = U i * Meet.Marker.word S U from
      funext fun _ => Finset.prod_insert hi]
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
