module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal

/-!
# Returning the local observable to the origin

The two magnetic legs are read at the front of the spectator list.
This fixes their ordering before applying stationarity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Plane (Atom)

def placed (y : Config 2 (m+1)) (a : Atom) : Config 2 (m+2) :=
  Fin.cons (y 0 + a.point 0) (Fin.cons (y 0 + a.point 1) (Fin.tail y))

def positions (k : ℕ) (y : Config 2 (m+1)) (a : Atom) : Fin (m+2) → Site :=
  let x := grid k (remote y)
  Fin.cons (-x 0 + grid k a.point 0) (Fin.cons (-x 0 + grid k a.point 1)
    (fun i => -x 0 + x i.succ))

theorem placed_distinct (hy : y ∈ domain m) (a : Atom) :
    Function.Injective (Gap.withCenter (placed y a)) := by
  have hn (i : Fin 2) : y 0 + a.point i ∉ Set.range (Gap.withCenter (Fin.tail y)) := by
    rintro ⟨j, he⟩
    have he' : remote y j = a.point i := by rw [remote, he, add_sub_cancel_left]
    have h := remote_high hy j
    rw [he'] at h
    linarith only [h, below a i]
  have h₀ (i : Fin 2) : y 0 + a.point i ≠ 0 := fun he => hn i ⟨0, by rw [he]; rfl⟩
  have hs (i : Fin 2) : y 0 + a.point i ∉ Set.range (Fin.tail y) :=
    fun ⟨j, he⟩ => hn i ⟨j.succ, he⟩
  have htail := Fin.cons_injective_iff.mp (tail_distinct hy)
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr
    ⟨?_, Fin.cons_injective_iff.mpr ⟨hs 1, htail.2⟩⟩⟩
  · rintro ⟨j, hj⟩
    cases j using Fin.cases with
    | zero => exact h₀ 0 hj
    | succ j =>
      cases j using Fin.cases with
      | zero => exact h₀ 1 hj
      | succ j => exact htail.1 ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    cases j using Fin.cases with
    | zero => exact a.distinct.ne (by decide : (1 : Fin 2) ≠ 0) (add_left_cancel hj)
    | succ j => exact hs 0 ⟨j, hj⟩

theorem positions_limit (y : Config 2 (m+1)) (a : Atom) :
    Tendsto (fun k => position (mesh k) ∘ positions k y a) atTop (𝓝 (placed y a)) := by
  have he (b : Spacing) (u v : Site) : position b (-u+v) = -position b u + position b v := by
    funext i
    simp [position, mul_add]
  have hr (i) := tendsto_pi_nhds.mp (grid_limit (remote y)) i
  have ha (i) := tendsto_pi_nhds.mp (grid_limit a.point) i
  have h₀ : -remote y 0 = y 0 := by simp [remote, Gap.withCenter]
  have hx := (hr 0).neg
  rw [h₀] at hx
  simp only [positions, Stencil.position_cons, he, placed]
  refine Stencil.tendsto_cons (hx.add (ha 0)) (Stencil.tendsto_cons (hx.add (ha 1)) ?_)
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [Function.comp_apply, he]
  simpa only [Function.comp_apply, remote, Gap.withCenter, Fin.cons_succ,
    add_sub_cancel] using! hx.add (hr i.succ)

theorem shift (hν : IsFreeBoundaryState betaChi ν) (Z : Gap.Local c n)
    (z : Spacing → Spacing) (l : Fin m → Fin 2) (y : Config 2 (m+1)) (a : Atom) (j : ℕ) :
    Gap.pairing ν (test z (n j) a) (far Z z l y j) =
      Gap.pairing ν (Z.X j) (spinWord z (mesh (n j))
        (Fin.cons (a.label 0) (Fin.cons (a.label 1) l)) (positions (n j) y a)) := by
  let x := grid (n j) (remote y)
  let H := test z (n j) a * spinWord z (mesh (n j)) l (Fin.tail x)
  have hH : IsBoundedObservable H :=
    (test_bounded _ _ _).mul (spinWord_bounded _ _ _ _)
  have hsame (v : Site) (σ : SpinConfiguration 2) :
      QFTInfra.LatticeMaximalCorrelation.translate v σ =
        QFTInfra.Lattice.MaximalCorrelation.translate v σ := rfl
  refine Eq.trans ?_ ((integral_translate_mul hν (x 0) (Z.bounded j) hH).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [far, Transfer.group, Gap.PointSource.slots, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Transfer.magnetic, Gap.Local.source, H, Pi.mul_apply,
      spinWord, Fin.tail, hsame,
      QFTInfra.Lattice.MaximalCorrelation.translate, add_zero, x]
    ring
  · refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [H, Pi.mul_apply, spinWord, positions, test, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, QFTInfra.Lattice.MaximalCorrelation.translate, Fin.tail, x]
    simp [mul_assoc]

theorem test_limit (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hG : Z.Profile ν z G)
    (l : Fin m → Fin 2) (hy : y ∈ domain m) (a : Atom) :
    Tendsto (fun j => Gap.pairing ν (test z (n j) a) (far Z z l y j)) atTop
      (𝓝 (value G c l y a)) := by
  simp only [shift hν]
  have hh := placed_distinct hy a
  simpa only [one_mul] using! hG.presents.tendsto
    (Fin.cons (a.label 0) (Fin.cons (a.label 1) l)) (fun j => positions (n j) y a)
      hh ((positions_limit y a).comp hn) (hG.analytic_target _ hh).continuousAt

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
