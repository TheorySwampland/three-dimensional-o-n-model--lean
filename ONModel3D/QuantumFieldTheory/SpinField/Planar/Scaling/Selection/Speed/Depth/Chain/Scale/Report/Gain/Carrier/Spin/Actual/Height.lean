module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Cubic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The removal of all magnetic levels up to three near a cluster law.
Its size does not depend on the block ratio, and its rest beats the
number of cells for every large ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (axialUnit)
open Selection.Network Selection.Network.Height
open Selection.Network.Eliminate (sampleMesh)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Selection.Network.Height.Window (readings inner outer outside synth Bent)
open ContinuousLinearMap (adjoint)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {R : Spacing}
    {Δ C D q q' : ℝ}

/-- The removed function of radius `i`, in the coordinates of a basis. -/
def lowAt (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (R : Spacing) {I : Type} [Fintype I]
    (e : OrthonormalBasis I ℝ (Eliminate.low Q Δ q)) {c : Spacing} (X : I → readings (chamber 0 c)) (i : ℕ)
    (a : I → ℝ) : Ω → ℝ :=
  template e turn ν (fun j => Window.inside hS (axialUnit hν) (sampleMesh R i) i (X j)) (∑ x, a x • e x)

/-- The coordinates of the low part of a function of radius `i`. -/
def coefAt [FiniteDimensional ℝ (Eliminate.low Q Δ q)] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (R : Spacing) {I : Type} [Fintype I]
    (e : OrthonormalBasis I ℝ (Eliminate.low Q Δ q)) {c : Spacing} (X : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit)) (i : ℕ) (Z : Ω → ℝ) (x : I) : ℝ :=
  ⟪e x,coefficient e ν (fun j => Window.inside hS (axialUnit hν) (sampleMesh R i) i (X j))
    (fun j => outside hS (axialUnit hν) (sampleMesh R i) (Y j)) Z⟫

theorem lowAt_even (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {I : Type} [Fintype I]
    (e : OrthonormalBasis I ℝ (Eliminate.low Q Δ q)) {c : Spacing} (X : I → readings (chamber 0 c)) {i : ℕ}
    (hi : 1 ≤ i) (a : I → ℝ) : lowAt hν hS R e X i a ∈ Even ν := template_even e hi _ _

theorem lowAt_add (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {I : Type} [Fintype I]
    (e : OrthonormalBasis I ℝ (Eliminate.low Q Δ q)) {c : Spacing} (X : I → readings (chamber 0 c)) (i : ℕ)
    (a b : I → ℝ) : lowAt hν hS R e X i (a+b) =
      fun σ => lowAt hν hS R e X i a σ+lowAt hν hS R e X i b σ := by
  unfold lowAt
  rw [← template_add]
  refine congrArg _ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => add_smul _ _ _

theorem lowAt_smul (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {I : Type} [Fintype I]
    (e : OrthonormalBasis I ℝ (Eliminate.low Q Δ q)) {c : Spacing} (X : I → readings (chamber 0 c)) (i : ℕ)
    (t : ℝ) (a : I → ℝ) : lowAt hν hS R e X i (t • a) = fun σ => t*lowAt hν hS R e X i a σ := by
  unfold lowAt
  rw [← template_smul]
  refine congrArg _ ?_
  rw [smul_sum]
  exact sum_congr rfl fun x _ => mul_smul _ _ _

theorem inside_abs (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) (i : ℕ)
    {V : Set (QFTInfra.Foundation.Point 2)} (X : readings V) {B : ℝ} (hB : 0 ≤ B) (hX : ∀ ω, |X.val ω| ≤ B)
    (σ : Ω) : |(Window.inside hS z a i X).val σ| ≤ B := by
  unfold Window.inside
  split_ifs with h
  · exact hX _
  · change |(0:ℝ)| ≤ B
    rwa [abs_zero]

/-- The number of cells is beaten by the gap above three. -/
theorem ratio_small {H δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop,
    2*((width m:ℝ)^3*H*((1+H)*(m:ℝ)^(-(3+6*δ)))) ≤ 1 := by
  have h₁ : Tendsto (fun m : ℕ => 54*|(H*(1+H))| * (m:ℝ)^(-(6*δ))) atTop (𝓝 (54*|(H*(1+H))| * 0)) :=
    ((tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop 1] with m hm hm₁
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm₁
  have h₂ : (width m:ℝ)^3 ≤ 27*(m:ℝ)^3 := by
    have h₃ : (width m:ℝ) ≤ 3*m := by
      have : width m ≤ 3*m := by unfold width; omega
      exact_mod_cast this
    calc
      _ ≤ (3*(m:ℝ))^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 3
      _ = _ := by ring
  have h₄ : (m:ℝ)^3*(m:ℝ)^(-(3+6*δ)) = (m:ℝ)^(-(6*δ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hm₀]
    congr 1
    push_cast
    ring
  have h₅ : 0 < (m:ℝ)^(-(3+6*δ)) := Real.rpow_pos_of_pos hm₀ _
  calc
    _ = 2*(width m:ℝ)^3*(m:ℝ)^(-(3+6*δ))*(H*(1+H)) := by ring
    _ ≤ 2*(width m:ℝ)^3*(m:ℝ)^(-(3+6*δ))*|(H*(1+H))| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ 2*(27*(m:ℝ)^3)*(m:ℝ)^(-(3+6*δ))*|(H*(1+H))| := by gcongr
    _ = 54*|(H*(1+H))| * ((m:ℝ)^3*(m:ℝ)^(-(3+6*δ))) := by ring
    _ ≤ 1 := by rw [h₄]; exact hm

theorem exists_removal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : 3 < q') (hm : Middle ν S p Q R C) (hh : Hidden hν S p Q R (2/R.val) q' D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ Eliminate.low Q Δ (3+10*δ) = Eliminate.low Q Δ 3 ∧
      ∃ (_ : FiniteDimensional ℝ (Eliminate.low Q Δ (3+10*δ))) (I : Type) (_ : Fintype I) (e : OrthonormalBasis I ℝ (Eliminate.low Q Δ (3+10*δ)))
        (hc : (half R).val ≤ 1) (X : I → readings (chamber 0 (half R))) (C₁ : ℝ), 0 < C₁ ∧
        (Eliminate.low Q Δ (3+10*δ)).orthogonalProjectionOnto.comp (synth e (inner s hc ∘ X)) = 1 ∧
        ‖synth e (inner s hc ∘ X)‖ ≤ 2 ∧ ∀ H, 0 < H → Pin H → ∀ᶠ m : ℕ in atTop,
        ∃ Y : I → readings (remote 0 unit),
          let f := synth e (inner s hc ∘ X)
          let g := adjoint (synth e (outer s ∘ Y))
          (∀ i, Bent (Y i).val) ∧ ‖g.comp f-1‖ ≤ 1/4 ∧ ‖g‖ ≤ 2 ∧
          (m:ℝ)^(3+10*δ)*‖g-(Eliminate.low Q Δ (3+10*δ)).orthogonalProjectionOnto‖ ≤ 1 ∧
          ∃ η, 2*((width m:ℝ)^3*H*η) ≤ 1 ∧ ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop,
            law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
              Removal (Even ν) i (m*i) C₁ η (lowAt hν hS R e X i) (coefAt hν hS R e X Y i) := by
  obtain ⟨δ,hδ,hδ',hlow,hcubic⟩ := cubic hν hS hp hQ s hR hC hD hq hm hh
  refine ⟨δ,hδ,hδ',hlow,?_⟩
  have hfin : FiniteDimensional ℝ (Eliminate.low Q Δ (3+10*δ)) := s.finite _
  let e := stdOrthonormalBasis ℝ (Eliminate.low Q Δ (3+10*δ))
  obtain ⟨hc,X,A,_,hX,hX',hcubic⟩ := hcubic e
  choose b hb using fun j => (X j).property.2.1
  let B₀ := ∑ j, |b j|
  have hB₀ : 0 ≤ B₀ := sum_nonneg fun _ _ => abs_nonneg _
  have hbound (j) (ω : Field 2) : |(X j).val ω| ≤ B₀ := (hb j ω).trans ((le_abs_self _).trans
    (single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) (mem_univ j)))
  let κ := Fin (Module.finrank ℝ (Eliminate.low Q Δ (3+10*δ)))
  let C₀ := 2*(Fintype.card κ*B₀)+2*(2*C+1)
  have hC₀ : 0 < C₀ := by
    have : 0 ≤ Fintype.card κ*B₀ := by positivity
    unfold C₀
    linarith only [this,hC]
  refine ⟨hfin,κ,inferInstance,e,hc,X,(Fintype.card κ+1)*C₀,by positivity,hX,hX',fun H hH hpin => ?_⟩
  filter_upwards [hcubic,ratio_small (H := H) hδ,eventually_ge_atTop 2] with m hm hratio hm₂
  obtain ⟨Y,h₁,h₂,h₃,h₄,U,hU,h₅⟩ := hm
  refine ⟨Y,h₁,h₂,h₃,h₄,(1+H)*(m:ℝ)^(-(3+6*δ)),hratio,U,hU,?_⟩
  filter_upwards [h₅,eventually_ge_atTop 1] with i hi hi₁ hlaw
  exact (even_removal e hH hpin hν hi₁ hm₂ hC hB₀ (fun j σ => inside_abs hS _ _ _ _ hB₀
    (hbound j) σ) (hi hlaw)).coordinates e hC₀.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
