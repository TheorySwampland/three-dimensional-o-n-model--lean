module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Sandwich
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Products of lattice operators and the lattice form of a physical reading
have the product of the physical operators as limit, if some evolution stands
between the two factors. The lattice form of a reading near one side of a
vertical plane is supported on that side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Loop.Time.Light.Recover
open Equator.Plane (block_mono layer)
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

theorem Tame.mul {S T : ℕ → Whole ν →L[ℂ] Whole ν} (hS : Tame U S) (hT : Tame U T) :
    Tame U fun i => S i * T i := by
  obtain ⟨C,hC⟩ := hS
  obtain ⟨D,hD⟩ := hT
  refine ⟨C*D,?_⟩
  filter_upwards [hC,hD] with i h₁ h₂
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h₁ h₂ (norm_nonneg (T i)) ((norm_nonneg (S i)).trans h₁))

theorem Tame.congr {S T : ℕ → Whole ν →L[ℂ] Whole ν} (hS : Tame U S)
    (h : ∀ᶠ i in U, S i = T i) : Tame U T := by
  obtain ⟨C,hC⟩ := hS
  exact ⟨C,by filter_upwards [hC,h] with i h₁ h₂; rwa [← h₂]⟩

theorem tame_step (hν : IsFreeBoundaryState betaChi ν) (n : ℕ → ℕ) :
    Tame U fun i => step hν ^ n i :=
  ⟨1,.of_forall fun i => Energy.contract_pow (step_norm hν) (n i)⟩

theorem tame_adjoint {S : ℕ → Whole ν →L[ℂ] Whole ν} (hS : Tame U S) :
    Tame U fun i => (S i).adjoint := by
  obtain ⟨C,hC⟩ := hS
  exact ⟨C,hC.mono fun i hi => by rwa [LinearIsometryEquiv.norm_map]⟩

/-- The lattice operators of a physical reading. -/
def lattice (ν : ProbabilityMeasure Config) (W : Ultrafilter (ℕ × ℕ)) (X : operators Wave.Layer) (i : ℕ) :
    Whole ν →L[ℂ] Whole ν := Edge.rowWeak ν W i X

theorem lattice_bound {X : operators Wave.Layer} {K : ℝ} (hK : ∀ p, ‖X.val p‖ ≤ K) (i : ℕ) :
    ‖lattice ν W X i‖ ≤ K := Edge.genuine_bound ν W X hK i

theorem lattice_tame (X : operators Wave.Layer) : Tame U (lattice ν W X) :=
  ⟨X.property.choose,.of_forall fun i => lattice_bound X.property.choose_spec i⟩

variable {S S' : ℕ → Whole ν →L[ℂ] Whole ν} {P : Patch} {X : operators Wave.Layer} {ε : ℝ}

theorem limit_eventually (hS : Tame U S) (h : ∀ᶠ i in U, S i = S' i) :
    physicalLimit hν hW ht S = physicalLimit hν hW ht S' :=
  limit_congr hν hW ht hS (tendsto_const_nhds.congr' (h.mono fun i hi => by
    dsimp only
    rw [hi]
    have he : S' i - S' i = (0 : Whole ν →L[ℂ] Whole ν) :=
      ContinuousLinearMap.ext fun x => sub_self (S' i x)
    rw [he]
    exact (norm_zero (E := Whole ν →L[ℂ] Whole ν)).symm))

/-- A reading before evolution and an operator. -/
theorem limit_observe (hS' : Tame U S') (hε : 0 < ε)
    (he : ∀ᶠ i in U, S i = S' i * step hν ^ count t ε i) (hP : Framed (nested U W) t P)
    (hX : Wave.On (nested U W) P X) :
    physicalLimit hν hW ht (fun i => S i * lattice ν W X i) =
      physicalLimit hν hW ht S * observe hν (nested_le U hW) ht X := by
  have hS : Tame U S := (hS'.mul (tame_step hν _)).congr (he.mono fun i hi => hi.symm)
  refine limit_unique hν hW ht (hS.mul (lattice_tame X)) fun x y ξ η hx hy => ?_
  rw [mul_apply_eq_comp,limit_eventually hν hW ht hS he,limit_heat hν hW ht hS' hε,mul_apply_eq_comp]
  refine (limit_inner hν hW ht hS' (η := act (wholePower (step hν) (step_norm hν) (count t ε))
    (act (Edge.genuine ν W X) η)) hx ?_).congr' ?_
  · rw [toWhole_observe_heat hν hW ht hε hP hX,← hy,operator_vector,operator_vector]
  · filter_upwards [he] with i hi
    rw [hi]
    rfl

theorem lattice_adjoint (X : operators Wave.Layer) (i : ℕ) :
    (lattice ν W X i).adjoint = lattice ν W (dagger X) i := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (Edge.Heat.rowWeak_dagger (ν := ν) (W := W) (i := i) X).symm

theorem step_adjoint (n : ℕ) : (step hν ^ n).adjoint = step hν ^ n := by
  rw [← ContinuousLinearMap.star_eq_adjoint,star_pow,(step_positive hν).isSelfAdjoint.star_eq]

/-- A reading after evolution of an operator. -/
theorem observe_limit (hS' : Tame U S') (hε : 0 < ε)
    (he : ∀ᶠ i in U, S i = step hν ^ count t ε i * S' i) (hP : Framed (nested U W) t P)
    (hX : Wave.On (nested U W) P X) :
    physicalLimit hν hW ht (fun i => lattice ν W X i * S i) =
      observe hν (nested_le U hW) ht X * physicalLimit hν hW ht S := by
  have hS : Tame U S := ((tame_step hν _).mul hS').congr (he.mono fun i hi => hi.symm)
  have hp := (lattice_tame (ν := ν) (W := W) (U := U) X).mul hS
  have h := limit_observe hν hW ht (S := fun i => (S i).adjoint) (S' := fun i => (S' i).adjoint)
    (tame_adjoint hS') hε (he.mono fun i hi => by
      rw [hi,← ContinuousLinearMap.star_eq_adjoint,star_mul,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint,step_adjoint]) hP (on_adjoint hX)
  have hl : (fun i => (S i).adjoint * lattice ν W (dagger X) i) =
      fun i => (lattice ν W X i * S i).adjoint := by
    funext i
    rw [← lattice_adjoint,← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,
      ← star_mul,ContinuousLinearMap.star_eq_adjoint]
  rw [hl,limit_adjoint hν hW ht hp,limit_adjoint hν hW ht hS,← star_observe] at h
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_adjoint] at h'
  rw [h',← ContinuousLinearMap.star_eq_adjoint,star_mul,star_star,← ContinuousLinearMap.star_eq_adjoint,
    star_star]

/-- The plane region lies beyond the distance L in one coordinate direction. -/
def Beyond (L : ℝ) (D : Set ℂ) (j : Fin 2) (side : Bool) : Prop :=
  ∀ y ∈ D, let v := if j = 0 then y.re else y.im
    if side then L ≤ v else v ≤ -L

/-- The vertical lattice plane in front of the region. -/
def front (t : ℕ → ℝ) (L : ℝ) (side : Bool) (i : ℕ) : ℤ :=
  if side then ⌈L * Real.exp (t i)⌉ - 1 else -(⌈L * Real.exp (t i)⌉ - 1)

include hW in
/-- The rows of a reading of the region live behind that lattice plane. -/
theorem rows_beyond {D : Set ℂ} {L : ℝ} {j : Fin 2} {side : Bool} (hD : Beyond L D j side)
    (hP : InRect (nested U W) t D P) (hX : Wave.On (nested U W) P X) :
    ∀ᶠ i in U, ∃ B : Finset UniqueCFT.Entropy.Sweep.Site, rowOn W X i B ∧
      ∀ x ∈ B, if side then front t L side i + 1 ≤ Equator.Plane.place x j.succ
        else Equator.Plane.place x j.succ ≤ front t L side i - 1 := by
  classical
  obtain ⟨C,hC,hframe⟩ := hP.framed
  obtain ⟨u,v,huv,hrect⟩ := hP
  let good (i : ℕ) (x : UniqueCFT.Entropy.Sweep.Site) : Prop :=
    if side then ⌈L * Real.exp (t i)⌉ ≤ x j else x j ≤ -⌈L * Real.exp (t i)⌉
  let B (i : ℕ) := (layer ⌊C * Real.exp (t i)⌋₊).filter (good i)
  let Q : Patch := fun i _ => B i
  have hsub : ∀ᶠ p : Index in nested U W, P.bits p ⊆ Q.bits p := by
    filter_upwards [hframe,hrect] with p hp hr
    refine block_mono le_rfl fun x hx => Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [layer,Fintype.mem_piFinset]
      intro k
      have hk := abs_le.mp (hp x hx k)
      have h0 : 0 ≤ C * Real.exp (t p.1) := mul_nonneg hC.le (Real.exp_pos _).le
      refine Finset.mem_Icc.mpr ?_
      rw [Int.natCast_floor_eq_floor h0]
      have hl : -(x k) ≤ ⌊C * Real.exp (t p.1)⌋ :=
        Int.le_floor.mpr (by simpa only [Int.cast_neg] using neg_le.mp hk.1)
      exact ⟨neg_le.mp hl,Int.le_floor.mpr hk.2⟩
    · have hy := hD _ (huv (hr x hx))
      have hE := Real.exp_pos (t p.1)
      have hv : (if j = 0 then (samplePoint t p.1 x).re else (samplePoint t p.1 x).im) =
          (Real.exp (t p.1))⁻¹ * (x j : ℝ) := by
        rw [samplePoint,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,Real.exp_neg]
        fin_cases j <;> simp [UniqueCFT.Entropy.Sweep.embed]
      simp only [hv] at hy
      change if side then ⌈L * Real.exp (t p.1)⌉ ≤ x j else x j ≤ -⌈L * Real.exp (t p.1)⌉
      cases side
      · simp only [Bool.false_eq_true,ite_false] at hy ⊢
        rw [le_neg]
        refine Int.ceil_le.mpr ?_
        push_cast
        rw [inv_mul_le_iff₀ hE] at hy
        linarith only [hy]
      · simp only [ite_true] at hy ⊢
        refine Int.ceil_le.mpr ?_
        rw [le_inv_mul_iff₀ hE] at hy
        linarith only [hy]
  have hfit : ∀ᶠ p : Index in nested U W, Q.bits p ⊆ Patch.total p := by
    refine eventually_nested.mpr (.of_forall fun i =>
      Eventually.filter_mono hW (eventually_curry_iff.mpr ?_))
    filter_upwards [Equator.Plane.Limit.eventually_layer (B i)] with n hn
    exact .of_forall fun _ => block_mono le_rfl hn
  filter_upwards [eventually_nested.mp (hX.mono hsub hfit)] with i hi
  refine ⟨B i,hi,fun x hx => ?_⟩
  have hg : good i x := (Finset.mem_filter.mp hx).2
  have hp : Equator.Plane.place x j.succ = x j := by
    fin_cases j <;> simp [Equator.Plane.place]
  rw [hp]
  unfold front
  unfold good at hg
  cases side
  · simp only [Bool.false_eq_true,ite_false] at hg ⊢
    omega
  · simp only [ite_true] at hg ⊢
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
