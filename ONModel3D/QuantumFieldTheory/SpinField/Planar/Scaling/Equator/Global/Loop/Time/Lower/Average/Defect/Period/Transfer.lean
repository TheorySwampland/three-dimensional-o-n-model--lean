module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Period.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Cost.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra

/-! Read the normalized finite defect bounds on the whole-plane Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Light.Slab (Cancellation)
open Light.Slab.Word (limits)
open Light.Slab.Angular (sectionAt matrixPeriod edgeNeighbourhood)
open Light.Plane (Whole step)
open Light.Edge (digit)
open Light.Frequency (displacedSample)
open NonGaussian (betaChi)
open Duality (trial)
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

theorem transfer (g : Layout) (hν : IsFreeBoundaryState betaChi ν)
    {m H L : ℕ} (hL : 100*m < g.L) (hL' : g.L ≤ L) (hd : Disjoint s t)
    (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ)
    {p : (ℤ → ℂ) →ₗ[ℂ] ℂ} (hp : Cancellation m H p)
    (h : ∀ᶠ j : ℕ in atTop,
      ∀ a c : ℕ+, g.d.val+a.val = 2*2^j*g.s.val → g.u.val+c.val = 2*2^j*g.s.val →
      Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(edgeNeighbourhood (s.image Prod.fst))) →
      Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(t.image Prod.fst)) →
      ∀ᶠ n : ℕ in atTop,
        ∀ (hs : ∀ x ∈ s, x.2 < n) (ht : ∀ x ∈ t, x.2 < n),
        let A := Light.Slab.Flat.layer n (g.d+a) (g.u+c)
        ‖trial A (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) hs X)
          (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) ht Y) p m g.L‖ ≤
          ‖A‖^(4*g.L)*Real.exp (-(m:ℝ))) (x y : Whole ν) :
    ‖p (displacedSample (step hν) (digit hν s X) (digit hν t Y) x y L)‖ ≤
      ‖x‖*(Real.exp (-(m:ℝ))*‖y‖) := by
  let P := Period.run g
  apply Duality.trial_bound P hν X Y hd hp (hL.trans_le hL') (Real.exp_pos _).le _ x y
  have hf : ∀ᶠ v in limits, ‖trial (P.K v) (P.present v X) (P.present v Y) p m g.L‖ ≤
      ‖P.K v‖^(4*g.L)*Real.exp (-(m:ℝ)) := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [h, Period.eventually_size g, (Period.run g).section_inj
      (edgeNeighbourhood (s.image Prod.fst)), (Period.run g).section_inj (t.image Prod.fst)]
      with j hj ⟨hj₁,hj₂⟩ hi ho
    have hdigits (U : Finset Bit) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ U, z.2 < n :=
      (eventually_all_finset U).mpr fun z _ => eventually_gt_atTop _
    filter_upwards [hj _ _ hj₁ hj₂ hi ho, hdigits s, hdigits t] with n hn hs ht
    rw [P.present_eq (j,n) hs X, P.present_eq (j,n) ht Y]
    exact hn hs ht
  exact hf.mono fun v hv => Duality.trial_mono _ _ _ p hL hL' hv

theorem unit_matrix {K : ℝ} (hK : 0 < K) (X : Matrix (Row s) (Row s) ℂ) (hX : ‖X‖ ≤ K) :
    ∃ A : Matrix (Row s) (Row s) ℂ, ‖A‖ ≤ 1 ∧ (K:ℂ) • A = X := by
  refine ⟨(K:ℂ)⁻¹ • X,?_,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hK.ne') X⟩
  rwa [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hK.le,inv_mul_le_iff₀ hK,mul_one]

theorem scale_sample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A X Y : E →L[ℂ] E) (c : ℂ) (x y : E) (L : ℕ) :
    displacedSample A (c • X) (c • Y) x y L = (c*c) • displacedSample A X Y x y L := by
  funext j
  change _ = (c*c) * displacedSample A X Y x y L j
  by_cases hj : 0 ≤ j <;>
    simp only [displacedSample,hj,ite_true,ite_false,mul_smul_comm,smul_mul_assoc,smul_smul,
      smul_apply,inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
