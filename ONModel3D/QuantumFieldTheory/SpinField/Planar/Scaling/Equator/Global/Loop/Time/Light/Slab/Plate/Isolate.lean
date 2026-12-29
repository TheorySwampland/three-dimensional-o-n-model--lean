module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Stride
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolating one time event after the two tilted displacements -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

/-- A single stride works throughout both tilted interpolation ranges and
for all allowed errors in the individual event times. -/
theorem isolate {I : Type*} [Fintype I] (hn : Fintype.card I ≤ 16)
    (i : I) (t : I → ℤ) (U V : I → Bool) (hUi : U i = true) (hVi : V i = true)
    {S m R T : ℕ} (hs : 1000 ≤ S) (hm : 0 < m) (hT : 32*R ≤ T)
    (hsmall : ∀ p : ℕ, 16*S ≤ p → p ≤ 256^16*(16*S) → 20*p*m ≤ R)
    (hnear : ∀ j, j ≠ i → |t j-t i| ≤ (T : ℤ)/2+4*R)
    (hfar : ∀ j, j ≠ i → U j = true → V j = true → (T : ℤ)/2-4*R ≤ |t j-t i|) :
    ∃ p : ℕ, 16*S ≤ p ∧ p ≤ 256^16*(16*S) ∧
      ∀ u v : ℕ, m ≤ u → u ≤ 2*m → m ≤ v → v ≤ 2*m →
      ∀ g : I → ℤ, (∀ j, |g j| ≤ 200*(m : ℤ)) → ∀ j, j ≠ i →
        let f l := t l+g l+(if U l then (p : ℤ)*u else 0)+(if V l then 4*(p : ℤ)*v else 0)
        2*((S*m : ℕ) : ℤ) ≤ |f j-f i| ∧ |f j-f i|+2*((S*m : ℕ) : ℤ) ≤ T := by
  obtain ⟨p,hp,hpHi,hstride⟩ := stride hn S m (by omega) hm (fun j => t j-t i)
  refine ⟨p,hp,hpHi,?_⟩
  have hpR : (20 : ℤ)*p*m ≤ R := by exact_mod_cast hsmall p hp hpHi
  clear hpHi hsmall
  have hT' : (32 : ℤ)*R ≤ T := by exact_mod_cast hT
  have hTlow : 16*(R : ℤ) ≤ (T : ℤ)/2 := by omega
  have hThi : (T : ℤ)/2+8*R ≤ T := by omega
  have hm' : (0 : ℤ) ≤ m := by exact_mod_cast hm.le
  have hSM := mul_le_mul_of_nonneg_right (show (1000 : ℤ) ≤ S by exact_mod_cast hs) hm'
  have hpSM := mul_le_mul_of_nonneg_right (show (16 : ℤ)*S ≤ p by exact_mod_cast hp) hm'
  have hw : 0 ≤ (p : ℤ)*m := mul_nonneg (Int.natCast_nonneg _) hm'
  have hSm : 0 ≤ (S : ℤ)*m := mul_nonneg (Int.natCast_nonneg _) hm'
  intro u v hu hu' hv hv' g hg j hji
  let f (l : I) := t l+g l+(if U l then (p : ℤ)*u else 0)+(if V l then 4*(p : ℤ)*v else 0)
  change 2*((S*m : ℕ) : ℤ) ≤ |f j-f i| ∧ |f j-f i|+2*((S*m : ℕ) : ℤ) ≤ T
  simp only [Nat.cast_mul]
  let A : ℤ := if U j then 0 else (p : ℤ)*u
  let B : ℤ := if V j then 0 else 4*(p : ℤ)*v
  let d : ℤ := -(A+B)
  have heq : f j-f i = (t j-t i)+d+(g j-g i) := by
    cases hU : U j <;> cases hV : V j <;> simp [f,d,A,B,hUi,hVi,hU,hV] <;> ring
  have huL := mul_le_mul_of_nonneg_left (show (m : ℤ) ≤ u by exact_mod_cast hu)
    (Int.natCast_nonneg p)
  have hvL := mul_le_mul_of_nonneg_left (show (m : ℤ) ≤ v by exact_mod_cast hv)
    (Int.natCast_nonneg p)
  have huH := mul_le_mul_of_nonneg_left (show (u : ℤ) ≤ 2*m by exact_mod_cast hu')
    (Int.natCast_nonneg p)
  have hvH := mul_le_mul_of_nonneg_left (show (v : ℤ) ≤ 2*m by exact_mod_cast hv')
    (Int.natCast_nonneg p)
  have hA : 0 ≤ A ∧ A ≤ 2*(p : ℤ)*m := by
    dsimp only [A]
    split <;> constructor <;> nlinarith only [hw,huL,huH]
  have hB : 0 ≤ B ∧ B ≤ 8*(p : ℤ)*m := by
    dsimp only [B]
    split <;> constructor <;> nlinarith only [hw,hvL,hvH]
  have hδ : |d| = A+B := by
    change |-(A+B)| = A+B
    rw [abs_neg, abs_of_nonneg (add_nonneg hA.1 hB.1)]
  have hδU : |d| ≤ 10*(p : ℤ)*m := by
    rw [hδ]
    nlinarith only [hA.2,hB.2]
  have herror : |g j-g i| ≤ 400*(m : ℤ) := by
    have he : |g j-g i| ≤ |g j|+|g i| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (g j) (-g i)
    linarith only [he,hg j,hg i]
  rw [heq]
  constructor
  · by_cases hsame : U j = true ∧ V j = true
    · have hd0 : d = 0 := by simp [d,A,B,hsame.1,hsame.2]
      rw [hd0,add_zero]
      have htri : |t j-t i| ≤ |t j-t i+(g j-g i)|+|g j-g i| := by
        calc
          _ = |(t j-t i+(g j-g i)) + -(g j-g i)| := by congr 1; ring
          _ ≤ _ := by simpa only [abs_neg] using abs_add_le (t j-t i+(g j-g i)) (-(g j-g i))
      have hbase := hfar j hji hsame.1 hsame.2
      nlinarith only [htri,hbase,herror,hTlow,hpR,hpSM,hSM,hSm]
    · have hδL : (p : ℤ)*m ≤ |d| := by
        rw [hδ]
        by_cases hU : U j = true
        · have hV : ¬ V j = true := fun he => hsame ⟨hU,he⟩
          have hb : B = 4*(p : ℤ)*v := by simp [B,hV]
          rw [hb]
          nlinarith only [hvL,hA.1,hw]
        · have ha : A = (p : ℤ)*u := by simp [A,hU]
          rw [ha]
          nlinarith only [huL,hB.1]
      have h := stride_gap hp hs hm (t j-t i) (g j-g i) (hstride j) herror d hδL hδU
      nlinarith only [h,hSm]
  · have htri : |t j-t i+d+(g j-g i)| ≤ |t j-t i|+|d|+|g j-g i| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have hbase := hnear j hji
    nlinarith only [htri,hbase,hδU,herror,hThi,hpR,hpSM,hSM,hSm,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
