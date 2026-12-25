module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Cumulant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Polar

/-! The separation of the mixed sixth cumulant with two legs in one component and
four in the other, summable/average.md, (2). Four multiples of the transverse
window select the mixed term, and polarization inside the cone gives all legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F f f' g h k l : Site →₀ ℝ}

theorem mixed_smul (f g : Site →₀ ℝ) (c : ℝ) (a b : ℕ) :
    mixed i j ν f (c • g) a b = c^b * mixed i j ν f g a b := by
  rw [mixed,map_smul,smul_pow,mul_smul_comm,map_smul,smul_eq_mul,mixed]

theorem Below.smul {c : ℝ} (hc : 0 ≤ c) (h : Below F f) : Below (c • F) (c • f) := fun x => by
  rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h x) hc

theorem Below.scale {a b : ℝ} (hab : a ≤ b) (h : Below (a • F) f) (hF : 0 ≤ F) :
    Below (b • F) f := fun x => (h x).trans (by
  rw [Finsupp.smul_apply,Finsupp.smul_apply]
  exact mul_le_mul_of_nonneg_right hab (hF x))

theorem Below.add {a b : ℝ} (h : Below (a • F) f) (h' : Below (b • F) g) :
    Below ((a+b) • F) (f+g) := fun x => by
  rw [add_smul,Finsupp.add_apply,Finsupp.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (h x) (h' x))

section
variable (hs : BoundaryState β ν) (hij : i ≠ j)
include hs hij

theorem six_cone (hg : ∀ x, 3 * |g x| ≤ f x) (hf : ∀ x, f x ≤ F x) :
    |six (average ν) (leg i f) (leg i f) (leg j g) (leg j g) (leg j g) (leg j g)| ≤
      72 * (green i ν F F * form i j ν F F F F) := by
  let K (c : ℝ) := moment i j ν f (c • g) 6 -
    15 * moment i j ν f (c • g) 4 * moment i j ν f (c • g) 2 + 30 * moment i j ν f (c • g) 2 ^ 3
  have hK (c : ℝ) (h0 : 0 ≤ c) (h3 : c ≤ 3) :
      |K c| ≤ 960 * (green i ν F F * form i j ν F F F F) := by
    refine sixth_abs hs hij (fun x => ?_) hf
    rw [Finsupp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans (hg x)
  have he : six (average ν) (leg i f) (leg i f) (leg j g) (leg j g) (leg j g) (leg j g) =
      (7/18 * K 0 - 13/24 * K 1 + 1/6 * K 2 - 1/72 * K 3) / 15 := by
    have e4 : mixed i j ν f g 2 4 = average ν (leg i f * leg i f *
        (leg j g * leg j g * (leg j g * leg j g))) := by rw [mixed]; congr 1; ring
    have e3 : mixed i j ν f g 0 4 = average ν (leg j g * leg j g * (leg j g * leg j g)) := by
      rw [mixed]; congr 1; ring
    have e2 : mixed i j ν f g 2 2 = average ν (leg i f * leg i f * (leg j g * leg j g)) := by
      rw [mixed]; congr 1; ring
    simp only [K,moment_six,moment_four,moment_two,mixed_smul]
    rw [six,← e4,← e3,← e2,← green_average,two_eq (spinSymmetric_of_isotropic hs.isotropic) hij,
      mixed_two,mixed_other hs hij]
    ring
  rw [he]
  have h0 := abs_le.mp (hK 0 le_rfl (by norm_num))
  have h1 := abs_le.mp (hK 1 zero_le_one (by norm_num))
  have h2 := abs_le.mp (hK 2 zero_le_two (by norm_num))
  have h3 := abs_le.mp (hK 3 zero_le_three le_rfl)
  have hp : 0 ≤ green i ν F F * form i j ν F F F F := by
    have := (abs_nonneg _).trans (hK 0 le_rfl (by norm_num))
    linarith
  exact abs_le.mpr ⟨by linarith [h0.1,h1.2,h2.1,h3.2],by linarith [h0.2,h1.1,h2.2,h3.1]⟩

/-- The product of the two-point form and of the deficit of a window. -/
def size (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Site →₀ ℝ) : ℝ :=
  green i ν F F * form i j ν F F F F

omit hs hij in
theorem size_smul (hs : IsSpinSymmetric ν) (c : ℝ) (F : Site →₀ ℝ) :
    size i j ν (c • F) = c^6 * size i j ν F := by
  rw [size,size,green_smul,green_comm,green_smul,form_smul,form_swap hs,form_smul,form_pair hs,
    form_smul,form_swap hs,form_smul]
  ring

theorem size_nonneg (hF : 0 ≤ F) : 0 ≤ size i j ν F :=
  mul_nonneg (green_nonneg hs hij hF hF) (form_nonneg hs hij F hF hF)

theorem six_diagonal (hf : Below ((2:ℝ) • F) f) (hg : Below ((4:ℝ) • F) g) (hF : 0 ≤ F) :
    |six (average ν) (leg i f) (leg i f) (leg j g) (leg j g) (leg j g) (leg j g)| ≤
      144 * size i j ν ((16:ℝ) • F) := by
  have key (w : Site →₀ ℝ) (hw : Below ((2:ℝ) • F) w) :
      |six (average ν) (leg i ((14:ℝ) • F + w)) (leg i ((14:ℝ) • F + w)) (leg j g) (leg j g)
        (leg j g) (leg j g)| ≤ 72 * size i j ν ((16:ℝ) • F) := by
    refine six_cone hs hij (fun x => ?_) fun x => ?_
    all_goals
      have h1 := abs_le.mp (hw x)
      have h2 := hg x
      have h3 := hF x
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.coe_zero,
        Pi.zero_apply] at h1 h2 h3 ⊢
      linarith [h1.1,h1.2]
  have h1 := abs_le.mp (key f hf)
  have h2 := abs_le.mp (key (-f) hf.neg)
  have h3 := abs_le.mp (key 0 fun x => by
    have := hF x
    simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.coe_zero,Pi.zero_apply,abs_zero] at this ⊢
    linarith)
  have hd := six_double (average ν) (leg i ((14:ℝ) • F)) (leg i f) (leg j g)
  rw [← map_add,← map_sub,sub_eq_add_neg] at hd
  rw [add_zero] at h3
  exact abs_le.mpr ⟨by linarith [h1.1,h2.1,h3.2],by linarith [h1.2,h2.2,h3.1]⟩

theorem six_same (hf : Below F f) (hf' : Below F f') (hg : Below ((4:ℝ) • F) g) :
    |six (average ν) (leg i f) (leg i f') (leg j g) (leg j g) (leg j g) (leg j g)| ≤
      72 * size i j ν ((16:ℝ) • F) := by
  have hF := hf.nonneg
  rw [← one_smul ℝ F] at hf hf'
  have h1 := abs_le.mp (six_diagonal hs hij (by
    have := hf.add hf'
    rwa [one_add_one_eq_two] at this) hg hF)
  have h2 := abs_le.mp (six_diagonal hs hij (by
    have := hf.add hf'.neg
    rwa [one_add_one_eq_two] at this) hg hF)
  have hp := six_polar (average ν) (leg i f) (leg i f') (leg j g)
  rw [← map_add,← map_sub,sub_eq_add_neg f f'] at hp
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

/-- The mixed sixth cumulant of six legs with dominated windows. -/
theorem six_abs (hf : Below F f) (hf' : Below F f') (hg : Below F g) (hh : Below F h)
    (hk : Below F k) (hl : Below F l) :
    |six (average ν) (leg i f) (leg i f') (leg j g) (leg j h) (leg j k) (leg j l)| ≤
      3 * 16^6 * size i j ν F := by
  have key (r s t : ℝ) (hr : |r| = 1) (hs' : |s| = 1) (ht : |t| = 1) :
      |six (average ν) (leg i f) (leg i f') (mix (leg j g) (leg j h) (leg j k) (leg j l) r s t)
        (mix (leg j g) (leg j h) (leg j k) (leg j l) r s t)
        (mix (leg j g) (leg j h) (leg j k) (leg j l) r s t)
        (mix (leg j g) (leg j h) (leg j k) (leg j l) r s t)| ≤ 72 * size i j ν ((16:ℝ) • F) := by
    have he : mix (leg j g) (leg j h) (leg j k) (leg j l) r s t =
        leg j (g + r • h + s • k + t • l) := by
      rw [mix,map_add,map_add,map_add,map_smul,map_smul,map_smul]
    rw [he]
    refine six_same hs hij hf hf' fun x => ?_
    have b (u : ℝ) (w : Site →₀ ℝ) (hu : |u| = 1) (hw : Below F w) : |u * w x| ≤ F x := by
      rw [abs_mul,hu,one_mul]; exact hw x
    have b0 := hg x
    have b1 := b r h hr hh
    have b2 := b s k hs' hk
    have b3 := b t l ht hl
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    have := abs_add_le (g x + r * h x + s * k x) (t * l x)
    have := abs_add_le (g x + r * h x) (s * k x)
    have := abs_add_le (g x) (r * h x)
    linarith
  have hm := six_mix (average ν) (leg i f) (leg i f') (leg j g) (leg j h) (leg j k) (leg j l)
  have n1 : |(1:ℝ)| = 1 := abs_one
  have n2 : |(-1:ℝ)| = 1 := by rw [abs_neg,abs_one]
  have a1 := abs_le.mp (key 1 1 1 n1 n1 n1)
  have a2 := abs_le.mp (key 1 1 (-1) n1 n1 n2)
  have a3 := abs_le.mp (key 1 (-1) 1 n1 n2 n1)
  have a4 := abs_le.mp (key (-1) 1 1 n2 n1 n1)
  have a5 := abs_le.mp (key 1 (-1) (-1) n1 n2 n2)
  have a6 := abs_le.mp (key (-1) 1 (-1) n2 n1 n2)
  have a7 := abs_le.mp (key (-1) (-1) 1 n2 n2 n1)
  have a8 := abs_le.mp (key (-1) (-1) (-1) n2 n2 n2)
  rw [size_smul (spinSymmetric_of_isotropic hs.isotropic)] at a1 a2 a3 a4 a5 a6 a7 a8
  dsimp only at hm
  exact abs_le.mpr
    ⟨by linarith [a1.1,a2.2,a3.2,a4.2,a5.1,a6.1,a7.1,a8.2],
      by linarith [a1.2,a2.1,a3.1,a4.1,a5.2,a6.2,a7.2,a8.1]⟩

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
