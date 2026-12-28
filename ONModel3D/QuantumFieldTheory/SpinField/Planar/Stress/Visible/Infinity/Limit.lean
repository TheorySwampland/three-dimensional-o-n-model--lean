module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Polarization

/-! # The two successive limits of a projected lattice pairing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Visitor
open Shell.Visitor (physical)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

variable {r : ℝ} {u : Point 2}

def reader (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (l : Fin m → Fin 2) (y : Config 2 m)
    (a : Fin 3) (r : ℝ) (u : Point 2) (t : ℝ) (j : ℕ) : ℝ :=
  pairing ν (polar a (fixedWord Z z l y j))
    (shift (meshSite (n j - 1) (r • u))
      (physical Δ B z (mesh (n j)) (Shell.Visitor.width t (mesh (n j))) (strain (pulse a) u)))

def wave (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) (l : Fin m → Fin 2)
    (y : Config 2 m) (a : Fin 3) (r : ℝ) (u : Point 2) : ℝ :=
  Compact.active G c Δ B (strain (pulse a) u) l (r • u) y

def Far (y : Config 2 m) (r : ℝ) : Prop :=
  ∀ u ∈ unitShell, Function.Injective (withCenter (Fin.cons (r • u) y))

theorem eventually_far (hy : Function.Injective (withCenter y)) :
    ∀ᶠ r in atTop, Far y r := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_all.mpr
    (fun i => eventually_gt_atTop (radius (y i)))] with r hr hR u hu
  have hh : r ≤ radius (r • u) := by
    rw [Geometry.radius_smul hr.le]
    exact le_mul_of_one_le_right hr.le hu.1
  refine Compact.injective_withCenter_cons.mpr ⟨?_, fun i hi => ?_,hy⟩
  · intro he
    rw [he] at hh
    simp [radius] at hh
    exact hr.not_ge hh
  rw [hi] at hh
  exact (hR i).not_ge hh

theorem reader_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (B : ℝ) (l : Fin m → Fin 2) (a : Fin 3) (hr : Far y r) (hu : u ∈ unitShell)
    {D : ℝ} (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      |reader ν Z z Δ B l y a r u t j| ≤ D) :
    |∑ s : Signs, wave G c Δ B l y a r (flip s u)| ≤ D := by
  let x (s : Signs) := r • flip s u
  let A (s : Signs) := strain (pulse a) (flip s u)
  have hf (s : Signs) : Function.Injective (withCenter (Fin.cons (x s) y)) :=
    hr _ (show u ∈ flip s ⁻¹' unitShell by rwa [flip_shell])
  have hlim := tendsto_finsetSum Finset.univ fun s (_ : s ∈ Finset.univ) =>
    Compact.active_limit hν hS h ht hn hd hG (show (A s).IsSymm from strain_symm ..) B l (hf s)
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [hb, self_mem_nhdsWithin, eventually_all.mpr
    (fun s => Compact.eventually_clear_one (hf s))] with t htD ht' hC
  have hx (s : Signs) : Tendsto (fun j => position (mesh (n j))
      (lattice s (meshSite (n j - 1) (r • u)))) atTop (𝓝 (x s)) := by
    simp only [flip_position]
    have hv := (flip s).continuous.continuousAt.tendsto.comp
      (((tendsto_meshSite (r • u)).comp (tendsto_sub_atTop_nat 1)).comp hn)
    rw [map_smul] at hv
    exact hv
  have hp := tendsto_finsetSum Finset.univ fun s (_ : s ∈ Finset.univ) =>
    Compact.Active.fixed (Δ := Δ) (B := B) hG hn (show 0 < t from ht') (hC s)
      (A s) l [] (hx s) (((tendsto_meshConfig y).comp (tendsto_sub_atTop_nat 1)).comp hn)
  refine le_of_tendsto hp.abs ?_
  filter_upwards [htD] with j hj
  rw [reader, projected_pin hν] at hj
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
