module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Permute

/-! # Translation of arbitrary separated words and their local charges -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}


variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} {l : Fin m → ι} {y : Config 2 m}

theorem PointSource.Joint.offset (h : PointSource.Joint ν Y H)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (l : Fin m → ι) (hy : Function.Injective y) (p : Point 2) :
    H m l (fun i => y i + p) = H m l y := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  let x := fun j => Stencil.site (mesh (n j)) ∘ y
  let u := fun j => Stencil.site (mesh (n j)) p
  let w := fun j i => u j + x j i
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y) :=
    Compact.representatives ha y
  have hu : Tendsto (fun j => position (mesh (n j)) (u j)) atTop (𝓝 p) :=
    Stencil.tendsto_site ha tendsto_const_nhds
  have hw : Tendsto (fun j => position (mesh (n j)) ∘ w j)
      atTop (𝓝 (fun i => y i + p : Config 2 m)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine (((tendsto_pi_nhds.mp hx i).add hu).congr fun j => ?_)
    funext d
    simp [w,position,mul_add,add_comm]
  have hi : Function.Injective (fun i => y i+p) := fun _ _ he => hy (add_right_cancel he)
  refine tendsto_nhds_unique (h.tendsto l hi hw) ((h.tendsto l hy hx).congr fun j => ?_)
  have hh := Transfer.invariant ((Threshold.reflected hν).1.stationary (u j))
    (Transfer.group_bounded (X := fun i => (Y (l i)).X j)
      (fun i => (Y (l i)).bounded j) (x j) Finset.univ).1
  refine hh.symm.trans (integral_congr_ae (ae_of_all _ fun σ => ?_))
  unfold Transfer.group
  refine Finset.prod_congr rfl fun i _ => congrArg ((Y (l i)).X j) ?_
  funext d
  simp [QFTInfra.LatticeMaximalCorrelation.translate, w, add_assoc]

namespace Tower
namespace Charge

variable {V : Point 2 → Point 2} {g : Point 2 → ℝ} {x : Point 2}

theorem T_offset (h : PointSource.Joint ν Y H) (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (l : Fin m → ι)
    (hi : Function.Injective (Fin.cons x y)) (A : Tensor) (p : Point 2) :
    T H τ l (fun i => y i + p) A (x+p) = T H τ l y A x := by
  have he : (Fin.cons (x+p) (fun i => y i + p) : Config 2 (m+1)) =
      fun i => (Fin.cons x y : Config 2 (m+1)) i + p := by
    funext i
    cases i using Fin.cases <;> simp
  simp only [T, he, h.offset hν hn _ hi p]

theorem offset (h : PointSource.Joint ν Y H) (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (l : Fin m → ι) (hy : Function.Injective y)
    (V : Point 2 → Point 2) (hg : Flat y g) (p : Point 2) :
    charge H τ l (fun i => y i + p) (fun x => V (x-p)) (fun x => g (x-p)) =
      charge H τ l y V g := by
  unfold charge
  rw [← integral_add_right_eq_self _ p]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hw : weight (fun z => V (z-p)) (fun z => g (z-p)) (x+p) = weight V g x := by
    ext a b
    simp only [weight,fderiv_comp_sub,add_sub_cancel_right]
  dsimp only
  rw [hw]
  by_cases hx : x ∈ Set.range y
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hg i
    rw [weight_zero V hc, T_zero, T_zero]
  exact T_offset h hν hn l (Fin.cons_injective_iff.mpr ⟨hx,hy⟩) _ p

theorem exchange (h : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (i j : ι) {x y : Point 2} (hxy : x ≠ y) (V : Point 2 → Point 2)
    (hg : Flat ![x,y] g) :
    charge H τ ![j,i] ![y,x] V g = charge H τ ![i,j] ![x,y] V g := by
  unfold charge
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  change T H τ ![j,i] ![y,x] (weight V g w) w =
    T H τ ![i,j] ![x,y] (weight V g w) w
  by_cases hx : w ∈ Set.range (![x,y] : Config 2 2)
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨c,hc⟩ := hg a
    rw [weight_zero V hc, T_zero, T_zero]
  have hi : Function.Injective (Fin.cons w (![x,y] : Config 2 2)) :=
    Fin.cons_injective_iff.mpr ⟨hx, Matrix.injective_pair_iff_ne.mpr hxy⟩
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hp := h.permute hn (Fin.cons (τ (a,b)) ![i,j]) hi
    (Equiv.swap (1:Fin 3) 2)
  have he {β : Type} (p u v : β) :
      Fin.cons p ![u,v] ∘ Equiv.swap (1:Fin 3) 2 = Fin.cons p ![v,u] := by
    funext k
    fin_cases k <;> simp [Equiv.swap_apply_def]
  rw [he, he] at hp
  exact congrArg (_ * ·) hp

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
