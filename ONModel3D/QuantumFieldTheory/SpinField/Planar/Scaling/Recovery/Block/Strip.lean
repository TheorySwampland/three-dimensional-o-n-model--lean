module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Stage

/-! Uniform loss for a bounded rectangle and for a finite
observation of its exterior. The remote set can be arbitrary on
the other side of the collar. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block

open NonGaussian MeasureTheory Filter
open Stress.Fixed.Construction.Displacement
open Report.White.Predict.Budget (Bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

theorem increment_of_budget (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hc : ∀ᶠ n : ℕ in atTop, Bound ν n 9 A) (M : ℕ) :
    Increment ν M (6 * (((M:ℝ)+2)^3*A)) := by
  filter_upwards [hc,eventually_ge_atTop 1] with n hv hn m k hm _ hp e hs B
  have h := Strip.all_faces hν hA hv hn hm hp hs B Finset.univ
  have he : (Finset.univ : Finset (Fin 3 × Bool)).card = 6 := by decide
  simpa only [Strip.stage_full,he,Nat.cast_ofNat,mul_div_assoc] using h

theorem increment_of_ramp (hν : IsFreeBoundaryState betaChi ν)
    (hs : Report.Layer.Ramp ν) (M : ℕ) : ∃ C : ℝ, 0 < C ∧ Increment ν M C := by
  obtain ⟨A,hA,h⟩ := hs 9
  exact ⟨_,by positivity,increment_of_budget hν hA h M⟩

theorem increment (hs : NineStep hν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Increment ν M C := by
  obtain ⟨d,hd⟩ := hs
  let b := Scaling.Equator.Window.Ramp.White.enlarge d
  have hv : ∀ᶠ n : ℕ in atTop, Bound ν n 9 b.price := by
    filter_upwards [hd,tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((2*b.H)^(4*b.p))] with n hr hn c K hk P Q hp hq hP hQ
    exact (Scaling.Equator.Window.Ramp.White.enlarge_step (hr c K hk)).bound hν
      (Scaling.Equator.Window.Ramp.White.point_bound hν n (le_max_right _ _)) hn hp hq hP hQ
  have ha := b.price_pos
  exact ⟨_,by positivity,increment_of_budget hν ha hv M⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block
