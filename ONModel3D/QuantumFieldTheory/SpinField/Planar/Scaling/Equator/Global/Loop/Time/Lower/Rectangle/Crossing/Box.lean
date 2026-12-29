module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology

/-! Maximum modulus on a closed rectangle and maximization on its imaginary axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Set Complex

def box (a b H : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ H}

def core (a b H : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ |z.im| < H}

private theorem box_prod (a b H : ℝ) :
    box a b H = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc (-H) H) := by
  ext z
  change (a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ H) ↔ (z.re ∈ Icc a b ∧ z.im ∈ Icc (-H) H)
  simp only [abs_le,mem_Icc,and_assoc]

private theorem core_prod (a b H : ℝ) :
    core a b H = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Ioo a b ×ˢ Ioo (-H) H) := by
  ext z
  change (a < z.re ∧ z.re < b ∧ |z.im| < H) ↔ (z.re ∈ Ioo a b ∧ z.im ∈ Ioo (-H) H)
  simp only [abs_lt,mem_Ioo,and_assoc]

theorem box_compact (a b H : ℝ) : IsCompact (box a b H) := by
  rw [box_prod]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

theorem core_open (a b H : ℝ) : IsOpen (core a b H) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))

theorem core_subset (a b H : ℝ) : core a b H ⊆ box a b H :=
  fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩

theorem closure_core {a b H : ℝ} (hab : a < b) (hH : 0 < H) : closure (core a b H) = box a b H := by
  rw [core_prod,box_prod,← Homeomorph.preimage_closure,closure_prod_eq,
    closure_Ioo hab.ne,closure_Ioo (neg_lt_self hH).ne]

theorem box_bound {a b H K : ℝ} {f : ℂ → ℂ}
    (hab : a < b) (hH : 0 < H) (_hK : 0 ≤ K)
    (hc : ContinuousOn f (box a b H)) (hd : DifferentiableOn ℂ f (core a b H))
    (hbound : ∀ z ∈ box a b H, z.re = a ∨ z.re = b ∨ |z.im| = H → ‖f z‖ ≤ K) :
    ∀ z ∈ box a b H, ‖f z‖ ≤ K := by
  have hb := (box_compact a b H).isBounded.subset (core_subset a b H)
  have hcl := closure_core hab hH
  have hd' : DiffContOnCl ℂ f (core a b H) := ⟨hd,hcl.symm ▸ hc⟩
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb hd' _ (hcl.symm ▸ hz)
  intro w hw
  rw [frontier,hcl,(core_open a b H).interior_eq] at hw
  apply hbound w hw.1
  by_contra h
  push Not at h
  exact hw.2 ⟨lt_of_le_of_ne hw.1.1 h.1.symm,lt_of_le_of_ne hw.1.2.1 h.2.1,
    lt_of_le_of_ne hw.1.2.2 h.2.2⟩

theorem axis_max {a b H : ℝ} {f : ℂ → ℂ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hH : 0 ≤ H) (hc : ContinuousOn f (box a b H)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ y : ℝ, |y| ≤ H → ‖f ((y : ℂ) * Complex.I)‖ ≤ M) ∧
      ∃ y : ℝ, |y| ≤ H ∧ ‖f ((y : ℂ) * Complex.I)‖ = M := by
  have hmap : MapsTo (fun y : ℝ => (y : ℂ) * Complex.I) (Icc (-H) H) (box a b H) := by
    intro y hy
    have h := abs_le.mpr hy
    simp [box,Complex.mul_re,Complex.mul_im,ha,hb,h]
  have hcont : ContinuousOn (fun y : ℝ => ‖f ((y : ℂ) * Complex.I)‖) (Icc (-H) H) :=
    hc.norm.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,neg_nonpos.mpr hH,hH⟩ hcont
  exact ⟨_,norm_nonneg _,fun w hw => hmax (abs_le.mp hw),y,abs_le.mpr hy,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
