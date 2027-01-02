module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Side

/-! The two reflected diagonal configurations vary continuously, so their mean gives a common local bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})
    (hk : Conformal K Δ)

open Fixed.Construction (isOpen_injective_config)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift DistinctAxisProjections)
variable {n : ℕ} {i : Fin 3} {e : Equiv.Perm (Fin n)} {k : Fin n} {x : Config 2 n}

namespace Cut

variable (p : Cut i e k) (c : Fin n → Fin 2)

private def square {m : ℕ} (K : Kernel 2) (d : Fin m → Fin 2) (y : Config 2 m) :=
  K _ (Fin.append d d) (Fin.append (flip ∘ y) y)

private theorem diagonal (K : Kernel 2) (u : Packet) : read K u u 0 = square K u.c u.x := by
  simp only [read,axis,time_zero,add_zero,square]

include hs in
private theorem continuous_square (u : Packet) : ContinuousAt (square K u.c) u.x := by
  let F (y : Config 2 u.n) := Fin.append (flip ∘ y) y
  have hf : Continuous F := by
    refine continuous_pi fun j => ?_
    cases j using Fin.addCases with
    | left j =>
      simp only [F,Fin.append_left,Function.comp_apply]
      exact continuous_flip.comp (continuous_apply j)
    | right j =>
      simp only [F,Fin.append_right]
      exact continuous_apply j
  have ha : Function.Injective (F u.x) := by
    simpa only [axis,time_zero,add_zero,F] using apart u u (le_refl (0:ℝ))
  exact ((hs _ (Fin.append u.c u.c)).continuousAt
    ((isOpen_injective_config _).mem_nhds ha)).comp hf.continuousAt

private theorem low_cont : Continuous p.lowPoint :=
  continuous_pi fun j => continuous_flip.comp
    ((turn_continuous i p.b).comp (continuous_apply (p.lo j)))

private theorem high_cont : Continuous p.highPoint :=
  continuous_pi fun j => (turn_continuous i (p.b+p.δ)).comp (continuous_apply (p.hi j))

include hs in
theorem price (hx : p.Good x) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ hy : p.Good y,
      (read K (p.low c hy) (p.low c hy) 0 + read K (p.high c hy) (p.high c hy) 0)/2 ≤ B := by
  let f (y : Config 2 n) :=
    (square K (c ∘ p.lo) (p.lowPoint y) + square K (c ∘ p.hi) (p.highPoint y))/2
  have hL : ContinuousAt (square K (c ∘ p.lo)) (p.lowPoint x) :=
    continuous_square hs (p.low c hx)
  have hR : ContinuousAt (square K (c ∘ p.hi)) (p.highPoint x) :=
    continuous_square hs (p.high c hx)
  have hc : ContinuousAt f x :=
    ((hL.comp p.low_cont.continuousAt).add (hR.comp p.high_cont.continuousAt)).div_const _
  refine ⟨f x + 1,?_⟩
  filter_upwards [hc.tendsto.eventually (gt_mem_nhds (lt_add_one (f x)))] with y hy h
  rw [diagonal,diagonal]
  exact le_of_lt hy

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
