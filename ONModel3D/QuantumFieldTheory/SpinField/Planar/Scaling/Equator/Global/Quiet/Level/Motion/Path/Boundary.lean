module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Cone

/-! Identify the magnetic vectors at the real and Euclidean faces
by uniqueness of spectral representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real ContDiff Topology
open QFTInfra.WightmanAxiom
open UniqueCFT.GNS.Spectrum.Wick (physics physicsEval_apply wordLaplace)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (ha : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W) {n : ℕ} {l : Fin n → Fin 2} {s t r : ℝ}
    {z : ℂ} {f g : Fin n → RealTest} {v : E}

def reading (l : Fin n → Fin 2) (g : Fin n → RealTest) : Reading :=
  List.ofFn fun i => (l i,g i)

theorem smul_kernel (c : ℂ) {k : Config 2 n → ℂ} (h : Carries hr ha hw l k v) :
    Carries hr ha hw l (fun p => c * k p) (c • v) := by
  obtain ⟨φ,rfl,hφ⟩ := h
  refine ⟨c • φ,map_smul _ _ _,fun p hp => ?_⟩
  rw [← physicsEval_apply,map_smul,physicsEval_apply,hφ p hp,smul_eq_mul]

include hW in
theorem edge (Δ : ℝ) (hs : 0 < s) (h : Windows f) (ht : t ≠ 0)
    (he : ∀ i, Image false t (f i) (g i)) (hp : ∀ x i, Tube.point z x i = (hyper t x i : ℂ))
    (hF : Carries hr ha hw l (kernel s (weights Δ s h) z) v) :
    ((|t| : ℝ) : ℂ)^n • v = value (unit Δ hs A) (reading l g) := by
  let φ := SchwartzMap.productTensor (JointField.complexify ∘ fun i =>
    stretch Δ (inv_pos.mpr hs) (g i))
  refine (smul_kernel hr ha hw _ hF).unique hr ha hw hW
    (k' := physics φ) ⟨φ,?_,fun _ _ => rfl⟩ fun p _ => (real_kernel Δ hs h ht he hp p).symm
  rw [unit,rescaled_value,reading,List.map_ofFn,value,letters,List.map_ofFn]
  dsimp only [φ]
  rw [joint_product]
  rfl

theorem euclidean (Δ : ℝ) (hs : 0 < s) (h : Windows f) (hr' : r < 0)
    (he : ∀ i, Image true (Real.exp r) (f i) (g i))
    (hF : Carries hr ha hw l (kernel s (weights Δ s h) (centre r)) v) :
    Carries hr ha hw l (wordLaplace (Chart.dilate Δ hs (Chart.ordered h hr' he)))
      ((Real.exp r : ℂ)^n • v) :=
  (smul_kernel hr ha hw _ hF).congr hr ha hw fun p _ => (euclidean_kernel Δ hs h hr' he p).symm

include hW in
theorem start (Δ : ℝ) (hs : 0 < s) (h : Windows f)
    (he : ∀ i, Image false 1 (f i) (g i))
    (hF : Carries hr ha hw l (kernel s (weights Δ s h) 0) v) :
    v = value (unit Δ hs A) (reading l g) := by
  have hp : ∀ x i, Tube.point 0 x i = (hyper 1 x i : ℂ) := by
    simpa only [Real.exp_zero,Complex.ofReal_zero] using Chart.point_real 0
  simpa only [abs_one,Complex.ofReal_one,one_pow,one_smul] using
    edge hr ha hw hW Δ hs h one_ne_zero he hp hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
