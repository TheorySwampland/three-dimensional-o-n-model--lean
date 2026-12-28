module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Unit

/-!
# A finite list of smooth magnetic readings for the whole cube

Use the translation modulus of the covariance rows to choose the
window radius, then discretize the coefficients on that fixed cover.
The original site weights may have arbitrary signs and may approach
any face of the open cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical Scaling NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {A p L : ℝ}

theorem net_of_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : 1 ≤ p) (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) p L n)
    (hA : 0 < A) (hu : ∀ᶠ a : Spacing in atBot,
      a.val ^ 3 * (z a).val ≤ A * Critical.amplitude ν (meshRadius a)) :
    Net ν S z := by
  classical
  intro C d hC hd
  have hc := cost_pos hA hC
  let ε := min 1 (d^2 / cost A C)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hd' : cost A C * ε ≤ d^2 := (le_div_iff₀' hc).mp (min_le_right _ _)
  obtain ⟨δ,hδ,hr⟩ := row_modulus hν hp hL hg hε
  let r := min (1/2) (δ/4)
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : 4*r ≤ δ := (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (min_le_right _ _)
  obtain ⟨ι,hι,⟨T⟩⟩ := exists_cover hr₀ (min_le_left _ _)
  obtain ⟨B,hB⟩ := T.round (by positivity : 0 < 1000000*C) hε
  let I := (B ×ˢ (Finset.univ : Finset (Fin (2 : ℕ+).val))).image
    (fun u => T.window u.1 u.2)
  refine ⟨I,?_,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hf
    exact T.window_inside _ _
  filter_upwards [hu, hr, tendsto_spacing_zero.eventually_le_const
    (by positivity : 0 < r/4)] with a hua hra ha V hV w hw k
  let t := a.val ^ 3 * (z a).val
  have ht : 0 < t := mul_pos (pow_pos a.property _) (z _).property
  let v (x : Site) := w x / t
  have hv (x) (hx : x ∈ V) : |v x| ≤ C := by
    rw [show v x = w x / t from rfl,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (hw x hx).trans_eq (mul_assoc ..)
  obtain ⟨b,hb,hb'⟩ := hB _ (T.coefficient_bound ha hC hV hv)
  have he := T.energy hν hC hε (min_le_left ..) ha ht.le hua
    (fun x y hxy => hra x y (hxy.trans hr₁)) hV hv (hb' a)
  refine ⟨T.window b k,Finset.mem_image.mpr
    ⟨(b,k),Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,rfl⟩,?_⟩
  have herr (σ : SpinConfiguration 2) :
      (∑ x ∈ V, w x * (σ x).val k) - ((z a).val • S a σ) (T.window b k) =
      weightedSpin (board a) (fun x => t * T.difference a V v b x) σ k := by
    have h₀ (x) : a.val ^ 3 * (z a).val * v x = w x := mul_div_cancel₀ _ ht.ne'
    simpa only [h₀] using! T.error_eq hS z hV v b k σ
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun σ =>
    congrArg abs (herr σ)))) (mean_bound hν hd (he.trans hd') k)

theorem net (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : 1 ≤ p) (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) p L n) :
    Net ν S z := by
  obtain ⟨A,_,hA,_,hu⟩ := unit_bounds hν hS h hμ
  exact net_of_bound hν hS hp hL hg hA (hu.mono fun _ ha => ha.1)

theorem net_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    Net ν S z := by
  obtain ⟨η,L,hη,hL,hg⟩ := regular hν hS ⟨z,μ,h,hμ⟩
  exact net hν hS h hμ (by linarith only [hη]) hL hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end
