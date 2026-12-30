module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Mixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Descend
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Orthogonal

/-! The point functions of a thermal field law are invariant under every
orthogonal map of all points. The mixed readings of tests and points follow
by a change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open Critical.Interaction (Kernel Reconstructs RepresentsSeparated)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {O : Stress.Tensor} {m n : ℕ}

/-- An orthogonal matrix as a linear equivalence of the points. -/
def move (O : Stress.Tensor) (hO : Oᵀ * O = 1) : Point 2 ≃L[ℝ] Point 2 :=
  (LinearEquiv.ofLinearMap O.mulVecLin Oᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul,mul_eq_one_comm.mp hO,Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul,hO,Matrix.mulVecLin_one])).toContinuousLinearEquiv

theorem move_apply (hO : Oᵀ * O = 1) (x : Point 2) : move O hO x = O *ᵥ x := rfl

/-- The motion of a test function. -/
def turned (O : Stress.Tensor) (hO : Oᵀ * O = 1) (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (move O hO).symm f

theorem turned_apply (hO : Oᵀ * O = 1) (f : RealTest) (x : Point 2) :
    turned O hO f (O *ᵥ x) = f x :=
  congrArg f ((move O hO).symm_apply_apply x)

theorem injective_turn (hO : Oᵀ * O = 1) {y : Config 2 n} :
    Function.Injective (fun i => O *ᵥ y i) ↔ Function.Injective y :=
  (move O hO).injective.of_comp_iff y

theorem config_preserving (hO : Oᵀ * O = 1) (n : ℕ) :
    MeasurePreserving (fun x : Config 2 n => fun i => O *ᵥ x i) volume volume :=
  volume_preserving_pi fun _ => by
    obtain ⟨g,hg⟩ := Stress.Fixed.Construction.Mesh.Grid.Cube.exists_frame O hO
    rw [show O.mulVec = Stress.Fixed.Construction.Mesh.Grid.turn g from
      funext fun x => (hg x).symm]
    exact Stress.Fixed.Construction.Mesh.Root.Frame.turn_preserving g

private theorem represents_turn {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} (hO : Oᵀ * O = 1) (hr : Reconstructs P M W) (hk : RepresentsSeparated M K) :
    RepresentsSeparated M (fun n l y => K n l fun i => O *ᵥ y i) := by
  intro n l
  let L : Config 2 n ≃L[ℝ] Config 2 n := ContinuousLinearEquiv.piCongrRight fun _ => move O hO
  have hL (x : Config 2 n) : L x = fun i => O *ᵥ x i := rfl
  refine ⟨(hk n l).1.comp L.contDiff.contDiffOn fun x hx => (injective_turn hO).mpr hx,?_⟩
  intro f hf hs
  let g : Test 2 n := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm f
  have hg (x : Config 2 n) : f x = g (L x) := congrArg f (L.symm_apply_apply x).symm
  have hgc : HasCompactSupport ⇑g := hf.comp_homeomorph L.symm.toHomeomorph
  have hgs : Disjoint (tsupport ⇑g) (coincidenceLocus 2 n) := by
    rw [Set.disjoint_left] at hs ⊢
    intro x hx hc
    have hx' : L.symm x ∈ tsupport ⇑f := by
      have := tsupport_comp_subset_preimage (⇑f) L.symm.continuous hx
      exact this
    refine hs hx' ?_
    obtain ⟨i,j,hij,he⟩ := hc
    exact ⟨i,j,hij,congrArg (move O hO).symm he⟩
  obtain ⟨hi,he⟩ := (hk n l).2 g hgc hgs
  have hp := config_preserving hO n
  have hm : MeasurableEmbedding fun x : Config 2 n => fun i => O *ᵥ x i :=
    L.toHomeomorph.measurableEmbedding
  dsimp only at hi he ⊢
  constructor
  · refine ((hp.integrable_comp_emb hm).mpr hi).congr (.of_forall fun x => ?_)
    change _ * g (L x) = _
    rw [← hg]
  · have hz : M n l f = M n l g := by
      refine hr.2.1.euclidean n l O 0 hO g f fun x => ?_
      rw [hg,hL]
      simp only [add_zero]
    rw [hz,he,← hp.integral_comp hm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ * g (L x) = _
    rw [← hg]

/-- All point functions have the full orthogonal symmetry. -/
theorem kernel_turn (hS : IsRawField S) (hP : P ∈ family S) (hO : Oᵀ * O = 1)
    (l : Fin n → Fin 2) (y : Config 2 n) :
    Equator.Magnetic.kernel P n l (fun i => O *ᵥ y i) = Equator.Magnetic.kernel P n l y := by
  by_cases hy : Function.Injective y
  · obtain ⟨M,W,hr,hk,_⟩ := Sparse.reconstructs hS hP
    exact (Equator.Magnetic.kernel_eq hr.1 (represents_turn hO hr hk) l hy).symm
  · simp only [Equator.Magnetic.kernel,ite_eq_right hy,ite_eq_right (mt (injective_turn hO).mp hy)]

theorem append_turn (x : Config 2 m) (y : Config 2 n) :
    Fin.append (fun i => O *ᵥ x i) (fun i => O *ᵥ y i) = fun i => O *ᵥ Fin.append x y i := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left,Fin.append_left]
  · rw [Fin.append_right,Fin.append_right]

theorem mixedValue_turn (hS : IsRawField S) (hP : P ∈ family S) (hO : Oᵀ * O = 1)
    (l : Fin m → Fin 2) (f : Fin m → RealTest) (l' : Fin n → Fin 2) (y : Config 2 n) :
    mixedValue P l (fun i => turned O hO (f i)) l' (fun i => O *ᵥ y i) =
      mixedValue P l f l' y := by
  have hm : MeasurableEmbedding fun x : Config 2 m => fun i => O *ᵥ x i :=
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin m => move O hO).toHomeomorph.measurableEmbedding
  rw [mixedValue,← (config_preserving hO m).integral_comp hm]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact congrArg₂ (· * ·) ((congrArg (Equator.Magnetic.kernel P (m+n) (Fin.append l l'))
    (append_turn x y)).trans (kernel_turn hS hP hO _ _))
      (Finset.prod_congr rfl fun i _ => turned_apply hO (f i) (x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
