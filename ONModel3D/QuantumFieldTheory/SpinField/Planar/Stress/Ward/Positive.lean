module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Plane

/-! Smooth dependence of a mixed Euclidean state on its positions in the
positive-time half-space. Tensor labels remain fixed in this parametrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Plane

open QFTInfra.CFT ScalarStressKernel Insertion.Radial

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x y : Config 2 n}

def Positive (x : Config 2 n) : Prop := Function.Injective x ∧ ∀ i, 0 < x i 0

def Positive.word (hx : Positive x) (l : Fin n → Fin 2 ⊕ Tensor) : Conservation.Word :=
  ⟨n, l, x, hx.1, hx.2⟩

theorem positive_open (n : ℕ) : IsOpen {x : Config 2 n | Positive x} := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h : ∀ᶠ y in 𝓝 z, ∀ i, 0 < y i 0 := eventually_all.mpr fun i =>
    ((show Continuous (fun y : Config 2 n => y i 0) by fun_prop).tendsto z).eventually_const_lt
      (hz.2 i)
  exact inter_mem ((Fixed.Construction.isOpen_injective_config n).mem_nhds hz.1) h

theorem Positive.eventually (hx : Positive x) : ∀ᶠ z in 𝓝 x, Positive z :=
  (positive_open n).mem_nhds hx

def positiveState (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) : Space G Δ := by
  classical
  exact if hx : Positive x then ket G Δ (hx.word l) else 0

theorem positiveState_eq (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2 ⊕ Tensor) (hx : Positive x) :
    positiveState G Δ l x = ket G Δ (hx.word l) := by
  rw [positiveState, dite_eq_left hx]

private def mirror (p : Config 2 n × Config 2 n) : Config 2 (n+n) :=
  Fin.append (fun i => Conservation.frame.mulVec (p.1 i)) p.2

private theorem mirror_smooth (n : ℕ) :
    ContDiff ℝ ∞ (mirror (n := n)) := by
  refine contDiff_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    refine contDiff_pi.mpr fun j => ?_
    simp only [mirror, Fin.append_left, Conservation.frame_diagonal, Matrix.mulVec_diagonal]
    fun_prop
  | right i => simp only [mirror, Fin.append_right]; fun_prop

theorem gram_positive (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2 ⊕ Tensor) :
    Gram.Smooth (positiveState G Δ l) {x | Positive x} := by
  refine ⟨positive_open n, fun z hz w hw => ?_⟩
  let L := Fin.append (transform Conservation.frame ∘ l) l
  have hi : Function.Injective (mirror (z,w)) :=
    Conservation.distinct_pair (Positive.word hz l) (Positive.word hw l)
  have hs := ((hg.smooth (n+n) L).contDiffAt
    ((Fixed.Construction.isOpen_injective_config _).mem_nhds hi)).comp (z,w)
      (mirror_smooth n).contDiffAt
  refine hs.congr_of_eventuallyEq ?_
  have he : ∀ᶠ p in 𝓝 (z,w), Positive p.1 ∧ Positive p.2 := by
    rw [nhds_prod_eq]
    exact (Positive.eventually hz).prod_mk (Positive.eventually hw)
  filter_upwards [he] with p hp
  rw [positiveState_eq _ _ _ hp.1, positiveState_eq _ _ _ hp.2, inner_ket hg]
  rfl

theorem positiveState_smooth (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2 ⊕ Tensor) (hx : Positive x) :
    ContDiffAt ℝ ∞ (positiveState G Δ l) x :=
  (gram_positive hg l).contDiffAt hx

end WardFlux.Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
