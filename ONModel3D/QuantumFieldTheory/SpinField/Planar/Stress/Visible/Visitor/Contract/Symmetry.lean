module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Zero

/-!
# Relabeling magnetic points in a mixed profile

No permutation invariance is assumed of the unidentified insertion.
A permutation of the spectator slots is exact in the lattice word
and hence persists at every separated configuration of the profile.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

variable {k d : ℕ} {r t : ℝ} {X : Config 2 k} {w : Fin k → ℝ}

open ContactGrid (spinWord)

theorem centered_comp (hi : Function.Injective (withCenter y)) {e : Fin k → Fin m}
    (he : Function.Injective e) : Function.Injective (withCenter (y ∘ e)) :=
  centered_iff.mpr ⟨(centered_iff.mp hi).1.comp he,fun i => (centered_iff.mp hi).2 (e i)⟩

theorem target_reindex (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) (e : Fin k ≃ Fin m) :
    target G c (l ∘ e) (y ∘ e) = target G c l y := by
  have hlim {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m)
      (hy : Function.Injective (withCenter y)) :
      Tendsto (fun j => pairing ν (V.X j)
        (spinWord z (mesh (n j)) l (meshSite (n j-1) ∘ y))) atTop (𝓝 (target G c l y)) := by
    have he : Tendsto (fun j => position (mesh (n j)) ∘ (meshSite (n j-1) ∘ y))
        atTop (𝓝 y) :=
      ((tendsto_meshConfig y).comp (tendsto_sub_atTop_nat 1)).comp hn
    simpa only [one_mul] using hG.presents.tendsto l _ hy he (hG.analytic_target l hy).continuousAt
  refine tendsto_nhds_unique (hlim _ _ (centered_comp hy e.injective))
    ((hlim l y hy).congr fun j => ?_)
  apply congrArg (pairing ν (V.X j))
  funext σ
  exact (Equiv.prod_comp e (fun i =>
    (z (mesh (n j))).val * (σ (meshSite (n j-1) (y i))).val (l i))).symm

theorem target_empty (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y))
    (q : Fin 0 → Fin 2) (u : Config 2 0) :
    target G c (Fin.append q l) (Fin.append u y) = target G c l y := by
  rw [Fin.append_left_nil q l rfl,Fin.append_left_nil u y rfl]
  exact target_reindex hn hG l hy (finCongr (Nat.zero_add m))

theorem centered_snoc {u : Config 2 d}
    (hi : Function.Injective (withCenter (Fin.append u (Fin.cons x y)))) :
    Function.Injective (withCenter (Fin.append (Fin.snoc u x) y)) := by
  rw [Fin.append_left_snoc]
  exact centered_comp hi (finCongr (Nat.succ_add_eq_add_succ d m)).injective

theorem target_snoc (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (q : Fin d → Fin 2) (a : Fin 2) (l : Fin m → Fin 2) {u : Config 2 d}
    (hi : Function.Injective (withCenter (Fin.append u (Fin.cons x y)))) :
    target G c (Fin.append (Fin.snoc q a) l) (Fin.append (Fin.snoc u x) y) =
      target G c (Fin.append q (Fin.cons a l)) (Fin.append u (Fin.cons x y)) := by
  rw [Fin.append_left_snoc, Fin.append_left_snoc]
  exact target_reindex hn hG _ hi (finCongr (Nat.succ_add_eq_add_succ d m))

theorem target_across (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (q : Fin d → Fin 2) (l : Fin m → Fin 2) {u : Config 2 d} (i : Index)
    (hi : Function.Injective (withCenter (Fin.append u (points t (x,y) i)))) :
    target G c (Fin.append q (labels l i)) (Fin.append u (points t (x,y) i)) =
      target G c (labels (Fin.append q l) i) (points t (x,Fin.append u y) i) := by
  have he : points t (x,Fin.append u y) i ∘ across d m = Fin.append u (points t (x,y) i) :=
    across_apply u _ _ y
  have hl : labels (Fin.append q l) i ∘ across d m = Fin.append q (labels l i) :=
    across_apply q _ _ l
  rw [← he] at hi
  have hj := centered_comp hi (across d m).symm.injective
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hj
  rw [← he,← hl]
  exact target_reindex hn hG _ hj (across d m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
