module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Translate

/-! The first defect of translational invariance is an ordinary
single-site invariant functional, even before stationary evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading Same)
open Meet.Restart.Layer (shiftMap)
open LocalTest (regular eliminate weight_root)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

def kernel (i : Site) : (Fin r →₀ ℕ) → Module.End ℝ (regular v.fixed) :=
  (weight_root v.estimates s.dynamics.potential s.dynamics.initial v.homogeneous i).gamma i

theorem kernel_zero (i : Site) : kernel s i 0 = eliminate v.estimates i :=
  (weight_root v.estimates s.dynamics.potential s.dynamics.initial v.homogeneous i).gamma_zero i

theorem shifted_kernel (u i : Site) (x : Series (Fin r) (regular v.fixed)) :
    linear (shiftMap v.fixed v.homogeneous u) (lift (kernel s i) x) =
      lift (kernel s (u+i)) (linear (shiftMap v.fixed v.homogeneous u) x) := by
  apply Series.ext
  intro d
  rw [term_linear,lift_term,map_sum,lift_term]
  refine sum_congr rfl fun a _ => ?_
  exact (Letter.Period.packet_gamma_translate s u i a.1 (term a.2 x)).symm

theorem translated_read (u : Site) (x : Series (Fin r) (regular v.fixed)) :
    reading (translated s u) x =
      reading s.dynamics.Q (linear (shiftMap v.fixed v.homogeneous u) x) := by
  apply MvPowerSeries.ext
  intro d
  rw [reading,reading,value_coeff,value_coeff]
  exact sum_congr rfl fun _ _ => rfl

theorem translated_site (u i : Site) (x : Series (Fin r) (regular v.fixed)) :
    reading (translated s u) (lift (kernel s i) x) = reading (translated s u) x := by
  rw [translated_read,translated_read,shifted_kernel]
  exact reading_single_site s (u+i) _

theorem first_read (d : Fin r →₀ ℕ) (u : Site)
    (h : Same d.degree (translated s u) s.dynamics.Q)
    (x : Series (Fin r) (regular v.fixed)) :
    coeff d (reading (translated s u) x - reading s.dynamics.Q x) =
      discrepancy (v := v) (term d s.dynamics.Q) u (term 0 x) := by
  rw [map_sub,reading,reading,value_coeff,value_coeff,← sum_sub_distrib,
    sum_eq_single_of_mem (d,0) (by simp),discrepancy_apply]
  · rfl
  rintro ⟨a,b⟩ hab hne
  have hv : a+b = d := mem_antidiagonal.mp hab
  have hb : b ≠ 0 := by
    rintro rfl
    rw [add_zero] at hv
    exact hne (Prod.ext hv rfl)
  have hu := congrArg Finsupp.degree hv
  rw [map_add] at hu
  have h₁ := mt (Finsupp.degree_eq_zero_iff _).mp hb
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h a (by omega)) _)

theorem first_site (d : Fin r →₀ ℕ) (u : Site)
    (h : Same d.degree (translated s u) s.dynamics.Q)
    (i : Site) (x : regular v.fixed) :
    discrepancy (v := v) (term d s.dynamics.Q) u (eliminate v.estimates i x) =
      discrepancy (v := v) (term d s.dynamics.Q) u x := by
  have hs : reading s.dynamics.Q (lift (kernel s i) (embed x)) =
      reading s.dynamics.Q (embed x) := reading_single_site s i _
  have he := first_read s d u h (lift (kernel s i) (embed x))
  rw [translated_site,hs,first_read s d u h,lift_initial,kernel_zero,initial] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
