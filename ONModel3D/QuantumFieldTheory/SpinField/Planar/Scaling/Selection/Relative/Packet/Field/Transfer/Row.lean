module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Origin

/-! Each probability and each mean of a finite test reads a finite
row. Translation of the row is exact on the lattice realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer

open Reference MeasureTheory Filter Critical NonGaussian Stress StatisticalMechanics
open Recovery.Smooth.Exterior
open Meet.Restart (Tight Regular boxUnit box_factor)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry
open QFTInfra.Foundation UniqueCFT.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {A : Type} [Fintype A] {P Q : Reader A}

def Windowed (P : Reader A) : Prop :=
  ∀ a, ∃ X : Sphere.Row, X.localCell ∧ ∀ ω, (P.law ω).mass a = X.apply ω

theorem Windowed.regular (h : Windowed P) : Regular P := by
  intro a
  obtain ⟨X,_,he⟩ := h a
  simp_rw [he]
  exact X.continuous_apply

theorem Windowed.tight (h : Windowed P) : Tight P := by
  intro a
  obtain ⟨X,hX,he⟩ := h a
  simp_rw [he]
  have hm : Measurable[information (core (1/2))]
      (fun ω : Field 2 => fun i => ω (componentTest (N := 2) (X.color i) (X.test i))) := by
    let _ : MeasurableSpace (Field 2) := information (core (1/2))
    apply Measurable.of_eval
    intro i
    refine evaluate (f := componentTest (N := 2) (X.color i) (X.test i)) fun x hx => ?_
    exact (componentTest_apply (N := 2) _ _ _).trans (by
      rw [hX.2 i x (lt_of_not_ge hx),zero_smul])
  exact X.continuous.measurable.comp hm

theorem Windowed.mean (h : Windowed P) (v : A → ℝ) :
    ∃ X : Sphere.Row, X.localCell ∧ ∀ ω, (P.law ω).mean v = X.apply ω := by
  let U (I : Finset A) := ∃ X : Sphere.Row, X.localCell ∧
    ∀ ω, (∑ a ∈ I, (P.law ω).mass a * v a) = X.apply ω
  suffices U Finset.univ from this
  have H (I : Finset A) : U I := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨a⟩ := (P.law 0).nonempty
      obtain ⟨X,hX,_⟩ := h a
      refine ⟨X.join X 0 0,hX.join hX _ _,fun ω => ?_⟩
      simp [Sphere.Row.join_apply]
    | @insert a I ha ih =>
      obtain ⟨X,hX,hx⟩ := h a
      obtain ⟨Y,hY,hy⟩ := ih
      refine ⟨X.join Y (v a) 1,hX.join hY _ _,fun ω => ?_⟩
      rw [Finset.sum_insert ha,hx,hy,Sphere.Row.join_apply,one_mul,mul_comm]
  exact H _

theorem Windowed.repeated (h : Windowed P) (hS : IsRawField S)
    (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) :
    Restart.Repeated L (Meet.Restart.sensor h.tight hS (boxUnit hν) L).read := by
  intro σ i
  ext a
  obtain ⟨X,hX,hx⟩ := h a
  simp only [Meet.Restart.sensor,box_factor,origin]
  exact (hx _).trans ((Restart.shifted_apply X i _).symm.trans
    ((Restart.sample_shift ν hS hX L i σ).trans (hx _).symm))

variable {P : Reader (A × Tag.Bits)}

theorem Windowed.visit (h : Windowed P) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (l : Filter ℕ) (j : Fin 2) :
    ∃ X : Sphere.Row, Sphere.Visit ν S l id (fun L =>
      Tag.average (Meet.Restart.sensor h.tight hS (boxUnit hν) L) j) X := by
  obtain ⟨X,hX,hx⟩ := h.mean (Tag.mark j)
  refine ⟨X,hX,?_,fun i => ?_⟩
  · intro ω
    rw [← hx]
    exact Law.abs_mean_bound _ fun _ => (Tag.abs_mark ..).le
  have he (L : ℕ) (σ : Ω) :
      Tag.average (Meet.Restart.sensor h.tight hS (boxUnit hν) L) j
        (StatisticalMechanics.shift (center 0 L i) σ) = (X.shifted i).apply (Sphere.sample ν S L σ) := by
    rw [Restart.sample_shift ν hS hX,← hx,Tag.average]
    change ((P.sensor.read _ 0).mean _) = _
    rw [origin]
    simp only [box_factor]
    rfl
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun k => ?_
  simp only [id_eq,he,sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer
