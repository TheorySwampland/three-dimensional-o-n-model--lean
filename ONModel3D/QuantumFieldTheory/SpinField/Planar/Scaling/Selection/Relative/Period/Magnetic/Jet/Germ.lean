module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Marker
public import UniqueCFT.Analysis.Rigidity.Arc.FormalColumn

/-! Real Taylor representatives of analytic measurements on a
finite set of coordinates. The derivative is formed before passage
to the stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open Reference.Substitution (Realizes realizes)
open UniqueCFT.Rigidity.Approx (series taylor constantCoeff_taylor_series)
open MvPowerSeries IsLocalRing Filter
open scoped Topology

variable {ι X : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : (ι → ℝ) → ℝ}

def formal (f : (ι → ℝ) → ℝ) := taylor (series f)

theorem constant (f : (ι → ℝ) → ℝ) : constantCoeff (formal f) = f 0 :=
  constantCoeff_taylor_series f

theorem realized (hf : AnalyticAt ℝ f 0) : Realizes (formal f) f :=
  realizes (Direction.has_divided hf)

theorem congr (he : f =ᶠ[𝓝 0] g) : formal f = formal g := by
  have h : series f = series g := by
    funext n
    exact congrArg ((n.factorial : ℝ)⁻¹ • ·) (he.iteratedFDeriv ℝ n).eq_of_nhds
  rw [formal,h]
  rfl

theorem linear [CompleteSpace X] {u : (ι → ℝ) → X} (hu : AnalyticAt ℝ u 0) (L : X →L[ℝ] ℝ) :
    formal (L ∘ u) = taylor (L.compFormalMultilinearSeries (Direction.divided u 0)) := by
  obtain ⟨_,h⟩ := Direction.has_divided hu
  exact (realized ((L.analyticAt _).comp hu)).unique
    (realizes (L.comp_hasFPowerSeriesOnBall h).hasFPowerSeriesAt)

theorem formal_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    formal (fun x => f x + g x) = formal f + formal g :=
  (realized (hf.add hg)).unique ((realized hf).add (realized hg))

theorem formal_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    formal (fun x => f x - g x) = formal f - formal g := by
  rw [eq_sub_iff_add_eq,← formal_add (f := fun x => f x - g x) (hf.sub hg) hg]
  simp

theorem formal_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    formal (fun x => f x * g x) = formal f * formal g :=
  (realized (hf.mul hg)).unique ((realized hf).mul (realized hg))

theorem formal_sum {A : Type} [Fintype A] {u : A → (ι → ℝ) → ℝ}
    (h : ∀ i, AnalyticAt ℝ (u i) 0) :
    formal (fun x => ∑ i, u i x) = ∑ i, formal (u i) :=
  (realized (Finset.analyticAt_fun_sum _ fun i _ => h i)).unique
    (Realizes.sum _ fun i _ => realized (h i))

open UniqueCFT.Rigidity.Arc (complexSeries scalar_derivative)

theorem derivative (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (j : ι)
    (he : g =ᶠ[𝓝 0] fun x => fderiv ℝ f x (Pi.single j 1)) :
    pderiv j (formal f) = formal g := by
  have h : complexSeries ι (pderiv j (formal f)) = complexSeries ι (formal g) := by
    rw [← complexSeries_pderiv]
    exact (scalar_derivative hf hg j he).symm
  ext d
  have hd := congrArg (coeff d) h
  simp only [complexSeries] at hd
  exact Complex.ofReal_injective hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
