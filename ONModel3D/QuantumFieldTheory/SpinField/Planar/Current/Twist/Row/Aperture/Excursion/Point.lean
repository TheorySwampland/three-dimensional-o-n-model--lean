module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Adaptive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold

/-! A pointwise bound for the two ordered time marks of a critical
bridge. The exterior-label separation and excursion radius choose
one fixed dyadic scale before the marked sites are specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Filter
open Scaling.Record.Contact (Annulus TimeBound region window)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Thermal (m_betaChi)
open Scaling.Thermal.Length.Newton.Contact (Roots)
open Threshold (betaChi_pos axial)
open Qualification (amplitude)

variable {ν : Law} {B : ℕ} {p A K M h : ℝ}

private theorem fit (V : Annulus) (d l : ℕ) (hh : 0 < h) :
    ∃ m : ℕ, ∀ j ≥ m, 4*(↑(16*(d*2^(j-m)):ℕ):ℝ) ≤ V.a/3*2^j ∧
      (↑(16*(d*2^(j-m)):ℕ):ℝ) ≤ h * 2^(j-l) := by
  have ha : 0 < V.a := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  obtain ⟨a,ha'⟩ := pow_unbounded_of_one_lt (4 * (16 * (d:ℝ)) / (V.a/3)) one_lt_two
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (16 * (d:ℝ) / h) one_lt_two
  let m := max a (b+l)
  have h₁ := (div_lt_iff₀' (by positivity : 0 < V.a/3)).mp ha'
  have h₂ := (div_lt_iff₀' hh).mp hb
  refine ⟨m,fun j hj => ?_⟩
  push_cast
  constructor
  · have he : a + (j-m) ≤ j := by unfold m at *; omega
    calc
      _ ≤ V.a/3 * 2^a * 2^(j-m) := by
        rw [← mul_assoc,← mul_assoc]
        rw [← mul_assoc] at h₁
        exact mul_le_mul_of_nonneg_right h₁.le (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two he) (by positivity)
  · have he : b + (j-m) ≤ j-l := by unfold m at *; omega
    calc
      _ ≤ h * 2^b * 2^(j-m) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₂.le (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two he) (by positivity)

private theorem room (V : Annulus) (j R : ℕ) : ∀ᶠ N in atTop, ∀ o ∈ region V j, Room N o R := by
  filter_upwards [eventually_ge_atTop (3*R + (V.C+2)*2^j)] with N hN o ho x hx
  refine Critical.mem_box_norm.mpr ((norm_le_norm_sub_add x o).trans ?_)
  rw [dist_eq_norm] at hx
  refine (add_le_add hx (Critical.mem_box_norm.mp ho)).trans ?_
  exact_mod_cast hN

theorem point (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : TimeBound ν B K)
    (hr : ∃ L T, 4 ≤ L ∧ 0 ≤ T ∧ Roots 0 T L)
    (V : Annulus) (l : ℕ) (hh : 0 < h) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ m, ∀ᶠ N in atTop,
      ∀ x ∈ region V j, ∀ y ∈ region V j, ∀ e ∈ window j, ∀ t : ℝ, t ≤ 2^(j-m) →
        (∑' v, ∑' w, ∑' r, entry V N j t (h*2^(j-l)) x y e v w r) ≤
          ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2) := by
  obtain ⟨L,T,hL,hT,hroot⟩ := hr
  let d := 4*(B+L+10)
  obtain ⟨m,hm⟩ := fit V d l hh
  obtain ⟨D,hD⟩ := Subsequence.adaptive hν hp hA hg hM hw
  obtain ⟨C,hC⟩ := scale hν hD m
  refine ⟨m,coefficient (32*d) L K C T,coefficient_pos ..,fun j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := hm j hj
  have hb : betaChi ∈ Set.Icc (betaChi/2) betaChi := ⟨half_le_self betaChi_pos.le,le_rfl⟩
  let i := j-m
  filter_upwards [ht i,hroot betaChi hb i (by rw [m_betaChi,mul_zero]),
    room V j (16*(d*2^i))] with N h₃ h₄ h₅ x _ y hy e _ t h₆
  exact entry_bound hν hB hK (hC i j (Nat.sub_add_cancel hj)) (Nat.sub_le ..) h₃
    hL hT h₄ (size B L i) (h₅ y hy) V h₁ h₂ h₆ x e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
