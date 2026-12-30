module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Trace.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Result
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases

/-! A family of trace words at prescribed times. Integrating the plane observations with their spatial weights gives the physical matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.WardFlux.Single (Fields)
open Selection.Network.Eliminate.Origin.Cap
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {n m : ℕ} {Q : FieldLaw 2} {L : Fin n → Letter}
    {d : Fin n → ℝ} {i : Fin n} {s q : ℝ} {y : Fin n → Plane}
    {G : ScalarStressKernel 2 (Fin 2)}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_apply)

def stamp (d : Fin n → ℝ) (y : Fin n → Plane) : Config 2 n :=
  fun i => place (d i) (y i)

def color (L : Fin n → Letter) : Fin n → Fin 2 :=
  fun i => (L i).color

def weight (Q : FieldLaw 2) (L : Fin n → Letter) (y : Fin n → Plane) : ℝ :=
  Real.sqrt (line Q 1) ^ n * ∏ i, (L i).plane (y i)

def pack (L : Fin n → Letter) : Set (Fin n → Plane) :=
  Set.pi Set.univ fun i => tsupport (L i).plane

def atTime (s : ℝ) (z : ℂ) : Point 2 := ![s,z.re,z.im]

def density (G : ScalarStressKernel 2 (Fin 2)) (L : Fin n → Letter)
    (d : Fin n → ℝ) (s : ℝ) (y : Fin n → Plane) (z : ℂ) : ℝ :=
  entry G (color L) (stamp d y) 0 0 (atTime s z)

def reading (G : ScalarStressKernel 2 (Fin 2)) (L : Fin n → Letter)
    (q : ℝ) (d : Fin n → ℝ) (s : ℝ) (y : Fin n → Plane) : ℝ :=
  ∫ z, plateAt q z * density G L d s y z

def sheet (G : ScalarStressKernel 2 (Fin 2)) (Q : FieldLaw 2) (L : Fin n → Letter)
    (d : Fin n → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  ∫ y, weight Q L y * density G L d s y z

def moment (Q : FieldLaw 2) (L : Fin n → Letter) (d : Fin n → ℝ) : ℝ :=
  ∫ y, weight Q L y * normalizedKernel Q n (color L) (stamp d y)

def slope (Q : FieldLaw 2) (L : Fin n → Letter) (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ y, weight Q L y *
    fderiv ℝ (normalizedKernel Q n (color L)) (stamp d y) (Pi.single i (QFTInfra.CFT.axis (d := 2) 0))

theorem pack_compact (L : Fin n → Letter) : IsCompact (pack L) :=
  isCompact_univ_pi fun i => (L i).plane_compact.isCompact

theorem weight_continuous (Q : FieldLaw 2) (L : Fin n → Letter) :
    Continuous (weight Q L) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (L i).plane_smooth.continuous.comp (continuous_apply i))

theorem mem_pack (h : weight Q L y ≠ 0) : y ∈ pack L := by
  intro i _
  exact subset_tsupport _ fun h₁ => h (by
    rw [weight,Finset.prod_eq_zero (Finset.mem_univ i) h₁,mul_zero])

theorem weight_compact (Q : FieldLaw 2) (L : Fin n → Letter) : HasCompactSupport (weight Q L) :=
  HasCompactSupport.of_support_subset_isCompact (pack_compact L) fun _ h => mem_pack h

theorem stamp_time (d : Fin n → ℝ) (y : Fin n → Plane) (i : Fin n) :
    stamp d y i 0 = d i := place_time _ _

theorem stamp_space (d : Fin n → ℝ) (y : Fin n → Plane) (i : Fin n) :
    (⟨stamp d y i 1,stamp d y i 2⟩ : ℂ) = Axis.Transfer.planeComplex (y i) := by
  apply Complex.ext <;>
    simp [stamp,place,Critical.Rotation.axis,coordinatePacketTransverse_apply,
      Fin.succAbove,Axis.Transfer.planeComplex]

theorem stamp_continuous : Continuous
    (fun p : (Fin n → ℝ) × (Fin n → Plane) => stamp p.1 p.2) := by
  unfold stamp place
  fun_prop

theorem stamp_fixed (d : Fin n → ℝ) : Continuous (stamp d) :=
  stamp_continuous.comp (continuous_const.prodMk continuous_id)

theorem stamp_injective (hd : Function.Injective d) (y : Fin n → Plane) :
    Function.Injective (stamp d y) := by
  intro i j he
  exact hd (by rw [← stamp_time d y i,← stamp_time d y j,he])

theorem atTime_continuous (s : ℝ) : Continuous (atTime s) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact Complex.continuous_re
  · exact Complex.continuous_im

theorem stamp_apart (hd : Function.Injective d) (hs : ∀ i, d i ≠ s)
    (y : Fin n → Plane) (z : ℂ) :
    Function.Injective (Fin.cons (atTime s z) (stamp d y)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,stamp_injective hd y⟩
  rintro ⟨i,hi⟩
  exact hs i ((stamp_time d y i).symm.trans (congrFun hi 0))

theorem stamp_shift (d : Fin n → ℝ) (y : Fin n → Plane) (c : ℝ) :
    stamp (fun i => d i + c) y = fun i => stamp d y i + c • QFTInfra.CFT.axis (d := 2) 0 := by
  funext i
  simp only [stamp,place,Critical.Rotation.axis,QFTInfra.CFT.axis,add_smul,add_right_comm]

theorem atTime_shift (s c : ℝ) (z : ℂ) :
    atTime (s+c) z = atTime s z + c • QFTInfra.CFT.axis (d := 2) 0 := by
  funext i
  fin_cases i <;> simp [atTime,QFTInfra.CFT.axis]


theorem density_continuous (hg : Fields G) (L : Fin n → Letter) (hd : Function.Injective d)
    (hs : ∀ i, d i ≠ s) : Continuous (fun p : (Fin n → Plane) × ℂ => density G L d s p.1 p.2) := by
  let k : Fin (n+1) → Fin 2 ⊕ Matrix (Fin 3) (Fin 3) ℝ :=
    Fin.cons (.inr (Matrix.single 0 0 1)) (.inl ∘ color L)
  let Y (p : (Fin n → Plane) × ℂ) : Config 2 (n+1) := Fin.cons (atTime s p.2) (stamp d p.1)
  have hY : Continuous Y := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact (atTime_continuous s).comp continuous_snd
    | succ i => exact (continuous_apply i).comp ((stamp_fixed d).comp continuous_fst)
  exact (hg.smooth _ k).continuousOn.comp_continuous hY fun p => stamp_apart hd hs _ _

theorem reading_integrable (hg : Fields G) (L : Fin n → Letter) (hd : Function.Injective d)
    (hs : ∀ i, d i ≠ s) (hq : 0 < q) (y : Fin n → Plane) :
    Integrable (fun z => plateAt q z * density G L d s y z) := by
  have hc : Continuous (density G L d s y) :=
    (density_continuous hg L hd hs).comp (continuous_const.prodMk continuous_id)
  exact ((plateAt_smooth q).continuous.mul hc).integrable_of_hasCompactSupport
    (plateAt_compact hq).mul_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
