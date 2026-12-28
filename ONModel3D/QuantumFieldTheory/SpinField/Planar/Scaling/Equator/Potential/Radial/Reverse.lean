module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Upper
import Mathlib.Tactic.Linarith

/-! Pass the reverse secant inequality to the physical order of limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

namespace Radial

/-- Reverse comparison against a fixed finite arm on one enlarged window. -/
def signed (a : ℕ) (g f : ℝ → ℝ) : ℝ :=
  ∫ s in band (a + 1), test a s * (g s - f s)

private theorem weighted {a : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (band (a + 1))) (hg : IntegrableOn g (band (a + 1))) :
    IntegrableOn (fun s => test a s * (g s - f s)) (band (a + 1)) :=
  IntegrableOn.continuousOn_mul (test_smooth a).continuous.continuousOn
    (show IntegrableOn (fun s => g s - f s) (band (a + 1)) from hg.sub hf) isCompact_Icc

theorem signed_mono {a : ℕ} {f g w : ℝ → ℝ}
    (hf : IntegrableOn f (band (a + 1))) (hg : IntegrableOn g (band (a + 1)))
    (hw : IntegrableOn w (band (a + 1))) (h : ∀ s, g s ≤ w s) :
    signed a g f ≤ signed a w f :=
  setIntegral_mono_on (weighted hf hg) (weighted hf hw) measurableSet_Icc
    (fun s _ => mul_le_mul_of_nonneg_left (sub_le_sub (h s) le_rfl) (test_range _ _).1)

private theorem signed_via {a : ℕ} {f g p q : ℝ → ℝ}
    (hf : IntegrableOn f (band (a + 1))) (hg : IntegrableOn g (band (a + 1)))
    (hp : IntegrableOn p (band (a + 1))) (hq : IntegrableOn q (band (a + 1))) :
    signed a g f ≤ signed a g q + mass (a + 1) (fun s => f s - p s) +
      mass (a + 1) (fun s => p s - q s) := by
  have h₁ := weighted hq hg
  have h₂ : IntegrableOn (fun s => |f s - p s|) (band (a + 1)) := (hf.sub hp).abs
  have h₃ : IntegrableOn (fun s => |p s - q s|) (band (a + 1)) := (hp.sub hq).abs
  unfold signed mass
  rw [← integral_add h₁ h₂]
  have hs : IntegrableOn (fun s => test a s * (g s - q s) + |f s - p s|) (band (a + 1)) :=
    h₁.add h₂
  rw [← integral_add hs h₃]
  apply setIntegral_mono_on (weighted hf hg) (hs.add h₃) measurableSet_Icc
  intro s _
  have hle (u v : ℝ) : test a s * (v - u) ≤ |u - v| :=
    (mul_le_mul_of_nonneg_left ((neg_sub u v) ▸ neg_le_abs (u - v))
      (test_range a s).1).trans (mul_le_of_le_one_left (abs_nonneg _) (test_range a s).2)
  simp only [Pi.add_apply]
  linarith only [hle (f s) (p s), hle (p s) (q s)]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
  {T : Secant ν S p δ} {G : ℕ → ℝ → ℝ}

/-- The reverse estimate is only needed on the fixed smooth tests,
at arbitrarily short arms, with a mesh threshold depending on both. -/
def Reverse (T : Secant ν S p δ) (G : ℕ → ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ a, ∀ ε > 0, ∀ᶠ k in atTop, ∃ᶠ n in atTop, ∀ᶠ i in atTop,
    signed a (fun s => G k (t i + s)) (T.row t n i) ≤ ε

theorem Reverse.upper (hr : Reverse T G t) (h : Lower T G t)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : T.Budget)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ × ℕ in angles, (∫ s, test a s * (G z.1 (t z.2 + s) - δ (Orbit.timeAct p s P))) < ε := by
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hP : P ∈ clusterLaws ν S p := ⟨_, hv, hl⟩
  have he : 0 < ε / 3 := by linarith only [hε]
  rw [eventually_curry_iff]
  filter_upwards [hr a _ he] with k hk
  obtain ⟨n, hn, hc⟩ := (hk.and_eventually
    ((T.limit_mass hν hS hp hT hP (a + 1)).eventually_lt_const he)).exists
  have hf := T.orbit_integrable hν hS hp hT hP (a + 1)
  have h₁ := T.limit_integrable hν hS hp hP n (a + 1)
  have h₂ := (T.row_mass hν hS hp ht hl n (a + 1) (h.arm n _)).eventually_lt_const he
  filter_upwards [hn, h₂, h.arm n (a + 1)] with i hi hi' hi''
  have hle := signed_via hf (h.radial k i _) h₁ hi''
  have heq : signed a (fun s => G k (t i + s)) (fun s => δ (Orbit.timeAct p s P)) =
      ∫ s, test a s * (G k (t i + s) - δ (Orbit.timeAct p s P)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [show test a s = 0 from not_ne_iff.mp (fun hh => hs (test_support a hh)), zero_mul]
  exact heq.symm.trans_lt (hle.trans_lt (by linarith only [hi, hi', hc]))

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
