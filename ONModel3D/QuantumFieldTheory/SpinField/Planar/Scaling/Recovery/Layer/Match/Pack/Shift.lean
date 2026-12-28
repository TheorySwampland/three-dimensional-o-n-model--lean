module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Variance

/-! A physical test is exactly one magnetic reading about its
rounded center. Evaluating its second moment only in the original
state, at the origin in the first color, supplies all probe inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open MeasureTheory StatisticalMechanics Critical QFTInfra.Foundation
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Letter.Bump (unit_nonneg)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

def weight (ν : State) (l : ℕ) (p : Point 2) (f : RealTest) (x : Site) :=
  Stair.window ν l f (anchor l p + x)

variable {p : Point 2} {s : ℝ} {f : RealTest} {ν : State}

theorem Supported.weight_nonneg (h : Supported p s f) (ν : State) (l : ℕ) (x : Site) :
    0 ≤ weight ν l p f x :=
  mul_nonneg (unit_nonneg ν l zero_le_one) (h.nonneg _)

theorem Supported.shifted (h : Supported p s f) (hp : ‖p‖ ≤ 1/4) (hs : s ≤ 1/8)
    (ν : State) (o : Site) (l : ℕ) (j : Fin 2) (i : Site) (σ : Ω) :
    Stair.field ν o l f j i σ =
      Energy.reading (center o l i + anchor l p) (radius l s) (weight ν l p f) j σ := by
  let U := move (anchor l p) (box (radius l s))
  let F := fun x => Stair.window ν l f x * (σ (center o l i + x)).val j
  have hh (x : Site) (hx : x ∉ U) : F x = 0 := by
    have he : f (Stair.point l x) = 0 := by
      by_contra hn
      exact hx (Pack.support (h.support _ hn))
    simp only [F,Stair.window,he,mul_zero,zero_mul]
  have ht (x : Site) (hx : x ∉ box l) : F x = 0 := by
    simp only [F,Stair.window,(h.interior hp hs).support hx,mul_zero,zero_mul]
  rw [Stair.field,Energy.reading,magnetic_apply,magnetic_apply]
  change (∑ x ∈ box l, F x) = _
  calc
    _ = ∑ x ∈ box l ∪ U, F x :=
      Finset.sum_subset Finset.subset_union_left (fun x _ hx => ht x hx)
    _ = ∑ x ∈ U, F x :=
      (Finset.sum_subset Finset.subset_union_right (fun x _ hx => hh x hx)).symm
    _ = _ := by
      unfold U
      rw [move,Finset.sum_map]
      simp [weight,F,shift,add_assoc]

theorem Supported.moment (h : Supported p s f) (hp : ‖p‖ ≤ 1/4) (hs : s ≤ 1/8)
    (hν : IsFreeBoundaryState betaChi ν) (o : Site) (l : ℕ) (j : Fin 2) (i : Site) :
    (∫ σ, Energy.reading (center o l i + anchor l p) (radius l s)
        (weight ν l p f) j σ ^ 2 ∂ν.toMeasure) =
      ∫ σ, Stair.field ν 0 l f 0 0 σ ^ 2 ∂ν.toMeasure := by
  simp_rw [h.shifted hp hs]
  exact fixed hν (h.weight_nonneg ν l) _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end
