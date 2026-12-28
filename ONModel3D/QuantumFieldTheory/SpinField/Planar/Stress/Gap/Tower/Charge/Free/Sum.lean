module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Functional

/-! # Total flux on a two-point chart with arbitrary magnetic spectators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

variable {L R : Module.End ℝ P.carrier}

theorem ActsAtPair.magnetic_sum (F : Realization P Δ B) (h : ActsAtPair F.action V L R)
    (l : Fin m → Fin 2) (x y : P.carrier)
    {u : Config 2 m} (hu : Function.Injective (place u)) :
    (∑ i : Fin m, localAction Δ (F.kernel (m+2)
        (labels (fun t : P.carrier => F.point t.val) F.spin l x y)) (place u) V i.succ.succ) =
      -F.kernel (m+2) (labels (fun t : P.carrier => F.point t.val) F.spin l (L x) y) (place u) -
       F.kernel (m+2) (labels (fun t : P.carrier => F.point t.val) F.spin l x (R y)) (place u) := by
  let k := labels (fun t : P.carrier => F.point t.val) F.spin l x y
  have hg (i : Fin (m+2)) : ∃ g, Isolates (place u) i g := by
    obtain ⟨r,hr⟩ := (isolated_small hu i).exists
    exact ⟨_,hr⟩
  choose g hg using hg
  have hsum := h.total F k hu hg
  have hmag (i : Fin m) : charge F.kernel F.stress k (place u) V (g i.succ.succ) =
      localAction Δ (F.kernel (m+2) k) (place u) V i.succ.succ :=
    F.magnetic k i.succ.succ (l i) (by simp [k,labels]) hu h.smooth h.killing
      (hg _).smooth (hg _).compact (hg _).here (hg _).there
  have he : place u 1 = point p₀ := by
    change PointSource.image (1/2) = point p₀
    rw [← Gap.Free.point_image]
    rfl
  have h0 := h.left F (Fin.cons (F.point y.val) (F.spin ∘ l)) hu rfl x (hg 0)
  have h1 := h.right F (F.point x.val) (F.spin ∘ l) hu he y (hg 1)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hsum
  simp only [hmag] at hsum
  change charge F.kernel F.stress k (place u) V (g 0) = _ at h0
  change charge F.kernel F.stress k (place u) V (g (Fin.succ 0)) = _ at h1
  rw [h0,h1] at hsum
  change (∑ i : Fin m, localAction Δ (F.kernel (m+2) k) (place u) V i.succ.succ) = _
  unfold labels
  linarith only [hsum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
