module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Grid.Common.Screen
import Mathlib.Tactic.Positivity

/-! The precision and radius thresholds for the two forecast reports
are uniform in the size of the enclosing box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Grid

open Filter Finset StatisticalMechanics UniqueCFT.Entropy NonGaussian
open Scaling.Equator.Window
open Ramp (Panel truth White.H)
open Recovery.Block.Screen (region Separates)

/-- The number of local disclosure histories contributes a fixed
polynomial in the enclosing box parameter to the two costs. -/
private theorem price {B k : ℕ} {C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X) :
    C*(((100*(B+1))^3 : ℕ)+1)^2/X^k ≤
      (C*((100:ℝ)^3+1)^2)*((B:ℝ)+1)^6/X^k := by
  have hB : 1 ≤ (B:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp : 1 ≤ ((B:ℝ)+1)^3 := one_le_pow₀ hB
  have he : (((100*(B+1))^3 : ℕ) : ℝ)+1 ≤ ((100:ℝ)^3+1)*((B:ℝ)+1)^3 := by
    push_cast
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add_right hp _
  have hh := pow_le_pow_left₀ (by positivity) he 2
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC |>.trans_eq ?_) (pow_nonneg hX _)
  rw [mul_pow, ← pow_mul, ← mul_assoc]

/-- The report facing each test lies on its own side of the plane.
Both information bounds use the same scale and the same plane record. -/
theorem common_forecast {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧
      ∀ᶠ X : ℝ in atTop, ∀ᶠ s : ℕ in atTop, ∀ B : ℕ, 1000 ≤ B →
      ∀ P Q J : Finset Site, P ⊆ box (B*s) → Q ⊆ box (B*s) →
        (∀ x ∈ P, 400*(s:ℤ) ≤ x 0) → (∀ x ∈ Q, x 0 ≤ -400*(s:ℤ)) →
        (∀ x ∈ J, x 0 = 0) →
        ∃ L R : Panel, L.Fits (box (2*B*s)) (D*X) ∧ R.Fits (box (2*B*s)) (D*X) ∧
          (∀ x ∈ L.support, 8*(s:ℤ) ≤ x 0) ∧ (∀ x ∈ R.support, x 0 ≤ -8*(s:ℤ)) ∧
          (∀ x ∈ L.support, ∀ y ∈ P, y ∉ move x (box s)) ∧
          (∀ x ∈ R.support, ∀ y ∈ Q, y ∉ move x (box s)) ∧
          Disjoint L.support R.support ∧ Disjoint J (L.support ∪ R.support) ∧
          cmi (White.H ν (boxSum ν s)) (truth Q) (truth J ∪ L.read) (truth P) ≤
            C*((B:ℝ)+1)^6/X^k ∧
          cmi (White.H ν (boxSum ν s)) (truth L.support) (truth J ∪ R.read) (truth Q) ≤
            C*((B:ℝ)+1)^6/X^k := by
  obtain ⟨C,D,hC,hD,h⟩ := Power.Screen.common_free hν k
  refine ⟨C*((100:ℝ)^3+1)^2,D,?_,hD,?_⟩
  · refine one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ?_)
    exact le_add_of_nonneg_left (by positivity)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with X hX hX₀
  filter_upwards [hX,eventually_ge_atTop (1:ℕ)] with s hg hs
  intro B hB P Q J hP hQ hp hq hJ
  let m := (100*(B+1))^3
  have hq' : ∀ x ∈ Q, 400*(s:ℤ) ≤ (-1:ℤ)*x 0 := by
    intro x hx
    have := hq x hx
    omega
  obtain ⟨T,V,htB,htN,htBox,htAxis,htClear,htSep⟩ :=
    geometry (a := 1) (.inl rfl) hs hB P hP (by simpa only [one_mul] using hp)
  obtain ⟨U,W,huB,huN,huBox,huAxis,huClear,huSep⟩ :=
    geometry (a := -1) (.inr rfl) hs hB Q hQ hq'
  have htJ : Disjoint J (region T (2*s)) := disjoint_left.mpr fun z hz ht => by
    have h₀ := hJ z hz
    have h₁ := htAxis z ht
    omega
  have huJ : Disjoint J (region U (2*s)) := disjoint_left.mpr fun z hz hu => by
    have h₀ := hJ z hz
    have h₁ := huAxis z hu
    omega
  obtain ⟨L,hL,hLscreen⟩ := hg m T htN htB J (Power.Screen.rectangular_of_disjoint htB htJ)
  obtain ⟨R,hR,hRscreen⟩ := hg m U huN huB J (Power.Screen.rectangular_of_disjoint huB huJ)
  have hLaxis (x) (hx : x ∈ L.support) : 8*(s:ℤ) ≤ x 0 := by
    simpa only [one_mul] using htAxis x (hL.1 hx)
  have hRaxis (x) (hx : x ∈ R.support) : x 0 ≤ -8*(s:ℤ) := by
    have h₀ := huAxis x (hR.1 hx)
    omega
  refine ⟨L,R,⟨hL.1.trans htBox,hL.2⟩,⟨hR.1.trans huBox,hR.2⟩,hLaxis,hRaxis,
    (fun x hx => htClear x (hL.1 hx)),(fun x hx => huClear x (hR.1 hx)),
    disjoint_left.mpr ?_,disjoint_union_right.mpr ⟨htJ.mono_right hL.1,huJ.mono_right hR.1⟩,?_,?_⟩
  · intro x hx hx'
    have h₀ := hLaxis x hx
    have h₁ := hRaxis x hx'
    omega
  · have hsep : Separates T s P Q V := htSep Q fun x hx => by
      have h₀ := hq x hx
      omega
    exact (hLscreen P Q V hsep).trans (price (zero_le_one.trans hC) hX₀)
  · have hsep : Separates U s Q L.support W := huSep L.support fun x hx => by
      have h₀ := hLaxis x hx
      omega
    exact (hRscreen Q L.support W hsep).trans (price (zero_le_one.trans hC) hX₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Grid
end
