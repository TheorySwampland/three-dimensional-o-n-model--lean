module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Failure

/-! Preserve the middle-arm clocks until the rejection has been
tested. Both assignments of the two terminal labels are counted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Amplitude (before rest rejected)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
    {T : Test I} {H : I → Prop} {U : I × I}
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})

def defect (T : Test I) (p : I → ℝ) (u v : List I) : Joint I :=
  fun r s => if T p r s then 0 else integrate (u++v) (Z g) s

def inspect (H : I → Prop) (T : Test I) (u v : List I) : Joint I :=
  fun _ p => integratePair H (defect g T p) p u v

def refusal (D H : I → Prop) (T : Test I) (x : I) (U : I × I) :=
  full g (x,x) U (integratePair D (inspect g H T) 1) / Z g 1

include ht

theorem measurable_defect (u v : List I) :
    Measurable fun z : (I → ℝ) × (I → ℝ) × (I → ℝ) =>
      defect g T z.1 u v z.2.1 z.2.2 :=
  Measurable.ite ht measurable_const
    ((measurable_integrate (u++v) (measurable_Z g)).comp (measurable_snd.comp measurable_snd))

theorem measurable_inspect (H : I → Prop) (u v : List I) :
    Measurable (Function.uncurry (inspect g H T u v)) := by
  suffices h : Measurable fun p => integratePair H (defect g T p) p u v from
    h.comp measurable_snd
  refine measurable_integrate' (before H u) (F := fun p r =>
    integrate (before H v) (defect g T p (rest H u) (rest H v) r) r) ?_ measurable_id
  exact measurable_integrate' (before H v) (F := fun z : (I → ℝ) × (I → ℝ) =>
    defect g T z.1 (rest H u) (rest H v) z.2)
    ((measurable_defect g ht _ _).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) measurable_snd

omit ht in
private theorem full_act (a b : I × I) (s : I → ℝ) :
    full g a b (fun u v => integrate (u++v) (Z g) s) =
      act (bare g a.1 b.1) (act (bare g a.2 b.2) (Z g)) s := by
  rw [act_act _ _ (measurable_Z g)]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_comm ..

omit ht in
theorem both_defects (z U : I × I) (T : Test I) (p r : I → ℝ) {s : I → ℝ}
    (hs : 0 ≤ s) :
    (if T p r s then 0 else read g s (Saving.pair z) (Saving.pair U)) =
      outlet g z U (defect g T p) r s + outlet g z U.swap (defect g T p) r s := by
  by_cases h : T p r s
  · simp [h,outlet,defect,full]
  simp only [h,outlet,defect,ite_false,full_act]
  apply (ENNReal.mul_right_inj (Z_pos g s).ne' (Z_top g s)).mp
  rw [mul_add,ENNReal.mul_div_cancel (Z_pos g s).ne' (Z_top g s),
    ENNReal.mul_div_cancel (Z_pos g s).ne' (Z_top g s)]
  exact sector g z.1 z.2 U.1 U.2 hs

theorem inspection (z : I × I) (hU : Out H U) (r p : I → ℝ) :
    outlet g z U (inspect g H T) r p =
      two g H z p (fun a => outlet g a U (defect g T p)) := by
  unfold outlet inspect
  rw [assign g z hU (K := defect g T p)
    (fun u v => (measurable_defect g ht u v).comp measurable_prodMk_left),
    mul_comm (Z g p),ENNReal.mul_div_cancel_right (Z_pos g p).ne' (Z_top g p)]
  rfl

theorem rejected_le (z : I × I) (hU : Out H U) (r : I → ℝ) {p : I → ℝ} (hp : 0 ≤ p) :
    rejected g H T z U p ≤
      outlet g z U (inspect g H T) r p + outlet g z U.swap (inspect g H T) r p := by
  have hk (u v : List I) : Measurable (Function.uncurry (defect g T p u v)) :=
    (measurable_defect g ht u v).comp measurable_prodMk_left
  rw [inspection g ht z hU r p,inspection g ht z (U := U.swap) ⟨hU.2,hU.1⟩ r p,
    ← two_add g H p z (F := fun a => outlet g a U (defect g T p))
      (fun a => measurable_outlet g a U hk)]
  exact two_mono g hp fun a _ b _ s hs => (both_defects g a U T p b hs.1).le

theorem refusal_le {D : I → Prop} (hDH : ∀ i, D i → H i) (hU : Out H U) (x : I) :
    Amplitude.missed g D H T x U ≤ refusal g D H T x U + refusal g D H T x U.swap := by
  have hu : Out D U := ⟨fun h => hU.1 (hDH _ h),fun h => hU.2 (hDH _ h)⟩
  have he (B : I × I) (hb : Out D B) :
      refusal g D H T x B = two g D (x,x) 1 (fun a => outlet g a B (inspect g H T)) := by
    rw [refusal,assign g (x,x) hb (measurable_inspect g ht H),
      mul_comm (Z g 1),ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]
  rw [he U hu,he U.swap ⟨hu.2,hu.1⟩,
    ← two_add g D 1 (x,x) (F := fun a => outlet g a U (inspect g H T))
      (fun a => measurable_outlet g a U (measurable_inspect g ht H))]
  exact two_mono g zero_le_one fun a _ r _ _ hp => rejected_le g ht a hU r hp.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
