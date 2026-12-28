module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Result

/-! All prefixes use the same observed Gaussian labels. The
budget is linear in the incoming information, also when it vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Budget.Trial
open Budget.Plan (Grid Reserve)
open Budget.Trial.Magnetic (old)
open Budget.Plan.Pulse (payment height allowance order domination)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m α C : ℝ}
    {a : Reserve α J} {i : Fin n} {A : Finset Magnetic.Tag} {u : Fin n → ℝ}

namespace Draw

variable {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw g hδ i ν a C p q s)

theorem inside (ha : Grid.Inside w.W A) : ∀ j ∈ A, j.2.1 ⊆ g.center i :=
  fun j hj => (ha j hj).trans w.center

def plan (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B) (hM : 0 < M)
    (hu : u ∈ cube (Fin n)) :
    w.t.MagneticPrice w.U w.W (fun A => ∫ t in Set.Icc (0:ℝ) 1,
      cmi (Magnetic.H g.μ (boxSum ν B)) (old (truth g.P))
        (old (g.seen (i.val+1) (Function.update u i t))) (Magnetic.fresh A))
      (allowance w.t.C (order w.t.σ) / ratio g.R w.j ^ 4)
      (24*M*C^2 * g.info (boxSum ν B) i.val u) := by
  have he : payment g.μ (boxSum ν B) g.J g.P (g.record i u) = fun A => ∫ t in Set.Icc (0:ℝ) 1,
      cmi (Magnetic.H g.μ (boxSum ν B)) (old (truth g.P))
        (old (g.seen (i.val+1) (Function.update u i t))) (Magnetic.fresh A) := by
    funext A
    simp only [payment,g.record_eq]
  rw [← he]
  have hi := g.info_nonneg (boxSum ν B) hb hδ i u
  refine height w.t w.U (g.resamples hb) (boxSum ν B) g.P_local g.jin (g.record i u)
    ?_ w.room (domination hν g.σ (w.room.trans g.contains)) (by positivity) ?_ ?_
    (fun _ ha => (w.control hν hb hM hu ha).1) (fun _ ha => (w.control hν hb hM hu ha).2)
  · intro t _ d hd
    exact g.seen_local _ _ (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hd))
  · exact fun ω b _ hi => w.t.covers_all (g.coreGap hδ i) w.width hi ω b
  · intro L hL
    simp only [g.record_eq]
    exact Budget.Plan.Measurable.integrable_cmi g (boxSum ν B) hb hδ i hu (w.inside hL)

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
