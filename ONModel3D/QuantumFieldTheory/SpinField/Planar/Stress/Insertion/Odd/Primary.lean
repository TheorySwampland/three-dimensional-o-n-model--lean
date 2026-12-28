module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Low-energy states with even spatial and internal parity are annihilated
by the special conformal generators once the axial estimate holds. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}


variable {q : ℝ} {n : ℕ} {z : Config 2 n} {l : Fin n → Fin 2}

theorem Internal.state (h : Internal x) (hl : ¬Balanced l) (hz : Good z) :
    ⟪x,Radial.state G Δ l z⟫_ℝ = 0 := by
  have he := h (hz.word l) hl
  rw [vector_eq_state] at he
  exact he

theorem SpatialEven.state (h : SpatialEven x) (l : Fin n → Fin 2) (hz : Good z) :
    ⟪x,Radial.state G Δ l (-z)⟫_ℝ = ⟪x,Radial.state G Δ l z⟫_ℝ := by
  have he := h (hz.word l)
  rw [vector_eq_state,vector_eq_state] at he
  exact he

theorem Internal.lowered (h : Internal x) (hc : G.IsConformal (fun _ => Δ))
    (hl : Lowers i x y) : Internal y := by
  intro a ha
  rw [hl.vector,Word.P]
  have hd := (hasDerivAt_const (0:ℝ) x).inner ℝ (step_state hc a.label a.good i)
  rw [inner_zero_left,add_zero] at hd
  have ht : Tendsto (step a.point i) (𝓝 0) (𝓝 a.point) := by
    simpa using (step_deriv a.point i).continuousAt.tendsto
  refine hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  exact (ht.eventually a.good.eventually).mono fun _ he => h.state ha he

theorem SpatialEven.lowered (h : SpatialEven x) (hc : G.IsConformal (fun _ => Δ))
    (hl : Lowers i x y) : SpatialOdd y := by
  intro a
  rw [hl.vector,hl.vector,Word.P,Word.P]
  have hd := (hasDerivAt_const (0:ℝ) x).inner ℝ (step_state hc a.label (good_neg a.good) i)
  have hd' := (hasDerivAt_const (0:ℝ) x).inner ℝ ((step_state hc a.label a.good i).scomp_of_eq
    0 (hasDerivAt_id' 0).neg (by simp))
  rw [inner_zero_left,add_zero] at hd
  rw [inner_zero_left,add_zero,neg_smul,one_smul,inner_neg_right] at hd'
  have ht : Tendsto (step (-a.point) i) (𝓝 0) (𝓝 (-a.point)) := by
    simpa using (step_deriv (-a.point) i).continuousAt.tendsto
  refine hd.unique (hd'.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually (good_neg a.good).eventually] with t he
  have he' : step a.point i (-t) = -step (-a.point) i t := by
    rw [step,step,neg_smul,neg_add,neg_neg]
  dsimp only [Function.comp_apply,Pi.neg_apply]
  rw [he',h.state a.label he]

theorem Gain.lowest (h : Gain (spin G) Δ q) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hx : x ∈ Band G Δ p) (hp : p-1 < q)
    (hi : Internal x) (he : SpatialEven x) : Lowest x := by
  intro i f
  obtain ⟨y,hy,hl⟩ := band_lowers hc hb hx i
  rw [← hl f,h.zero hc hb hy hp (hi.lowered hc hl) (he.lowered hc hl),inner_zero_left]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
